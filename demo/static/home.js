"use strict";

const diagram = document.getElementById("paper-diagram");
const snippet = document.getElementById("paper-snippet");
const snippetTitle = document.getElementById("paper-snippet-title");
const snippetContent = document.getElementById("paper-snippet-content");

diagram.addEventListener("click", (event) => {
  const step = event.target.closest("button[data-snippet]");
  if (!step) return;
  const example = document.getElementById(step.dataset.snippet);
  snippetTitle.textContent = step.getAttribute("aria-label");
  snippetContent.replaceChildren(example.content.cloneNode(true));
  const source = snippetContent.querySelector("pre");
  const numbers = document.createElement("span");
  numbers.className = "snippet-line-numbers";
  numbers.setAttribute("aria-hidden", "true");
  numbers.textContent = source.textContent.split("\n").map((_, index) => index + 1).join("\n");
  source.prepend(numbers);
  snippet.showModal();
});
