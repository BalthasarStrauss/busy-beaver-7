(* BSIM7_17140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41513732020 ops=22996990 p=12 *)
Lemma bsim_17140_00 : halts (TM_from_str "1RB1RF_0LC0RD_1LC1LD_0LE1RG_0RA1LF_1RA0RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22997006). vm_cast_no_check (eq_refl (Some true)). Qed.
