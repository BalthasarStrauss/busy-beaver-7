(* BSIM7_3258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40535860847102 ops=32504351 p=6 *)
Lemma bsim_3258_00 : halts (TM_from_str "1RB1RG_1RC1RE_1LD0LC_0RE1LC_0RF1RE_1RA0RC_---0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32504367). vm_cast_no_check (eq_refl (Some true)). Qed.
