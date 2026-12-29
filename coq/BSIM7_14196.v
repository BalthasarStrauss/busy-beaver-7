(* BSIM7_14196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50859793137 ops=24432168 p=12 *)
Lemma bsim_14196_00 : halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1LE0LF_0RF1LD_0RA1RF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24432184). vm_cast_no_check (eq_refl (Some true)). Qed.
