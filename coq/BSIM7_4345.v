(* BSIM7_4345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7006760144236 ops=30663897 p=7 *)
Lemma bsim_4345_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LD0RC_1LE---_1RA0RG_0LC1LA_1LA0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30663913). vm_cast_no_check (eq_refl (Some true)). Qed.
