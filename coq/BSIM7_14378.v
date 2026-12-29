(* BSIM7_14378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46726828932 ops=24958902 p=12 *)
Lemma bsim_14378_00 : halts (TM_from_str "1RB0LD_0LC1RF_1LE1RD_0RC1LG_1LA1RD_1RA0RE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24958918). vm_cast_no_check (eq_refl (Some true)). Qed.
