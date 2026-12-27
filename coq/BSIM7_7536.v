(* BSIM7_7536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54601129824015 ops=23926451 p=12 *)
Lemma bsim_7536_00 : halts (TM_from_str "1RB---_0RC0RA_1LD0LF_1RE0RC_0RF1RF_1LG0RB_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926467). vm_cast_no_check (eq_refl (Some true)). Qed.
