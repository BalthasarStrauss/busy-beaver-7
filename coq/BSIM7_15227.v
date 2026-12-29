(* BSIM7_15227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27213064666167 ops=23426943 p=10 *)
Lemma bsim_15227_00 : halts (TM_from_str "1RB1LF_1RC1RB_0RD0RC_1LE1RG_0RA---_1LA0LF_0RE1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23426959). vm_cast_no_check (eq_refl (Some true)). Qed.
