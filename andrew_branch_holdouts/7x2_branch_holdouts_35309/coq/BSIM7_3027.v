(* BSIM7_3027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36143039915 ops=26166416 p=12 *)
Lemma bsim_3027_00 : halts (TM_from_str "1RB0LF_0RC1RA_1LD0RE_1RE0LC_0RF1LE_0RG1LA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
