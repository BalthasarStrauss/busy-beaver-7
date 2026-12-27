(* BSIM7_8110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50188853160900 ops=35781519 p=12 *)
Lemma bsim_8110_00 : halts (TM_from_str "1RB0RG_0RC1RA_1RD0LE_1RE1RC_1LF---_1LG1LF_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35781535). vm_cast_no_check (eq_refl (Some true)). Qed.
