(* BSIM7_5899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84281755461888 ops=36954917 p=12 *)
Lemma bsim_5899_00 : halts (TM_from_str "1RB0RE_1RC0LC_1LD1LC_0RE1LA_1RF1RA_1LC1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36954933). vm_cast_no_check (eq_refl (Some true)). Qed.
