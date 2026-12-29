(* BSIM7_11972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891133746993 ops=25216847 p=12 *)
Lemma bsim_11972_00 : halts (TM_from_str "1RB---_1LB0RC_0RF1RD_1LC0LE_1LD1LF_0LG1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
