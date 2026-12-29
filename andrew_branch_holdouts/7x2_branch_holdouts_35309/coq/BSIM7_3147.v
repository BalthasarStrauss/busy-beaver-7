(* BSIM7_3147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36188301850 ops=26183466 p=12 *)
Lemma bsim_3147_00 : halts (TM_from_str "1RB1RE_1LC0RF_1RD1LB_1RF0RA_1RC0LB_1LG1RB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26183482). vm_cast_no_check (eq_refl (Some true)). Qed.
