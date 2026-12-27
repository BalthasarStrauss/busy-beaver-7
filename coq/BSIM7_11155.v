(* BSIM7_11155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126297081581607 ops=43355621 p=12 *)
Lemma bsim_11155_00 : halts (TM_from_str "1RB0RB_0LC0LG_1LE1RD_0RC0RD_1RF0LG_0LA1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43355637). vm_cast_no_check (eq_refl (Some true)). Qed.
