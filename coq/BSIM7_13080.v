(* BSIM7_13080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311706068159 ops=34925453 p=12 *)
Lemma bsim_13080_00 : halts (TM_from_str "1RB---_0RC1LF_1RD0RF_0RE1RD_1LF1RG_0LB0LF_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34925469). vm_cast_no_check (eq_refl (Some true)). Qed.
