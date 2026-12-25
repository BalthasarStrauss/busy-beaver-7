(* BSIM7_1382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35007735553888 ops=23185998 p=12 *)
Lemma bsim_1382_00 : halts (TM_from_str "1RB---_1RC1RB_0LD1LE_1LA1RE_1LF0RB_1LC1LG_1RG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23186014). vm_cast_no_check (eq_refl (Some true)). Qed.
