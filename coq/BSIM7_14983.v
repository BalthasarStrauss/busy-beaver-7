(* BSIM7_14983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54143406161 ops=26151919 p=12 *)
Lemma bsim_14983_00 : halts (TM_from_str "1RB0LE_0RC1RB_0LD1RE_1LA1LF_1LD1LG_1LD0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
