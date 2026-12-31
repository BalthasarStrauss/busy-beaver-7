(* BSIM7_18146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14561826357190 ops=20029399 p=12 *)
Lemma bsim_18146_00 : halts (TM_from_str "1RB0LF_0LB0RC_1RD0RG_0RE0RF_1RF1RA_1LA0LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20029415). vm_cast_no_check (eq_refl (Some true)). Qed.
