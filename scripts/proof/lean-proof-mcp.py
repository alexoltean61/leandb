#!/usr/bin/env python3
"""Serve Lean MCP over stdio inside the network-restricted proof sandbox."""

import asyncio
import os

from lean_lsp_mcp import config
from lean_lsp_mcp.server import apply_tool_configuration, mcp


async def serve():
  loop = asyncio.get_running_loop()

  def tick():
    # The sandbox blocks send() on asyncio's wakeup socket. A timer lets the
    # event loop process pending callbacks from the stdio worker threads.
    loop.call_later(0.05, tick)

  tick()
  await mcp.run_stdio_async()


if __name__ == "__main__":
  os.environ[config.ACTIVE_TRANSPORT_ENV] = "stdio"
  apply_tool_configuration(mcp)
  asyncio.run(serve())
