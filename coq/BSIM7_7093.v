(* BSIM7_7093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58380613345873 ops=21119256 p=12 *)
Lemma bsim_7093_00 : halts (TM_from_str "1RB1LE_0LC---_1RA0RD_1LE0RF_1LF1RC_1RG1LG_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21119272). vm_cast_no_check (eq_refl (Some true)). Qed.
