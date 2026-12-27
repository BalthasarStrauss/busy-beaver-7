(* BSIM7_7112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668950604 ops=23519284 p=12 *)
Lemma bsim_7112_00 : halts (TM_from_str "1RB1RG_1LC0RA_1RD1LC_1LG1RE_0LG0LF_1RA1LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519300). vm_cast_no_check (eq_refl (Some true)). Qed.
