(* BSIM7_5369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52657795595009 ops=22416282 p=12 *)
Lemma bsim_5369_00 : halts (TM_from_str "1RB---_1LC1RG_1RD0LC_0LE0RF_1RB0LB_0RD0RE_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22416298). vm_cast_no_check (eq_refl (Some true)). Qed.
