(* BSIM7_1027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43581414705 ops=2107883 p=6 *)
Lemma bsim_1027_00 : halts (TM_from_str "1RB0LC_1RC0LF_1RD0RB_0RE0LE_1RF0RA_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 2107899). vm_cast_no_check (eq_refl (Some true)). Qed.
