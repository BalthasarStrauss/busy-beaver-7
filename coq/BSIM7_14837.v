(* BSIM7_14837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56289774488 ops=20122295 p=12 *)
Lemma bsim_14837_00 : halts (TM_from_str "1RB0LD_0RC1RB_1RD1RE_1LA1RF_1LD0RC_1LF1LG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122311). vm_cast_no_check (eq_refl (Some true)). Qed.
