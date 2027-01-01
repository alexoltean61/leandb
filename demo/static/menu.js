"use strict";

const menu = document.querySelector(".page-menu");

menu.addEventListener("pointerenter", (event) => {
  if (event.pointerType === "mouse") menu.open = true;
});

menu.addEventListener("pointerleave", (event) => {
  if (event.pointerType === "mouse" && !menu.contains(document.activeElement)) menu.open = false;
});

menu.addEventListener("focusout", (event) => {
  if (!menu.contains(event.relatedTarget) && !menu.matches(":hover")) menu.open = false;
});
