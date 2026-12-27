(* BSIM7_3112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34036263786 ops=37330624 p=9 *)
Lemma bsim_3112_00 : halts (TM_from_str "1RB1RE_0RC0LF_1RD0LC_0LA1RB_1LB1RG_0RG0LD_1RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37330640). vm_cast_no_check (eq_refl (Some true)). Qed.
