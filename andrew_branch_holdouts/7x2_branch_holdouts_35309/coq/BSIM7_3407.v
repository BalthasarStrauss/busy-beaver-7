(* BSIM7_3407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49722151512209 ops=30306849 p=12 *)
Lemma bsim_3407_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LC0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306865). vm_cast_no_check (eq_refl (Some true)). Qed.
