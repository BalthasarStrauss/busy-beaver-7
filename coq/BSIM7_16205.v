(* BSIM7_16205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39436781106 ops=20856974 p=12 *)
Lemma bsim_16205_00 : halts (TM_from_str "1RB0RC_1LB1RA_0LD1LC_1LE1LA_1RG1LF_1LD0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20856990). vm_cast_no_check (eq_refl (Some true)). Qed.
