(* BSIM7_1659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48633765021893 ops=23335837 p=12 *)
Lemma bsim_1659_00 : halts (TM_from_str "1RB1RD_1LC0RC_1RG1LD_1RE1LB_---1LF_0RG0LB_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23335853). vm_cast_no_check (eq_refl (Some true)). Qed.
