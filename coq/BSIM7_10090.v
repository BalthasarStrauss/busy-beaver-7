(* BSIM7_10090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100878994397824 ops=24010497 p=12 *)
Lemma bsim_10090_00 : halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1RB0LF_1RF1LC_0RA0RC_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24010513). vm_cast_no_check (eq_refl (Some true)). Qed.
