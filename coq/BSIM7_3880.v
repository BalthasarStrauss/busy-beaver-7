(* BSIM7_3880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89140746082264 ops=34183033 p=10 *)
Lemma bsim_3880_00 : halts (TM_from_str "1RB0RA_1LC1RD_1LD0LC_0RE0RG_1RA0LF_1RD---_0RF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34183049). vm_cast_no_check (eq_refl (Some true)). Qed.
