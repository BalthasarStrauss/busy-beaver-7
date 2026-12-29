(* BSIM7_4229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746925596 ops=48018839 p=12 *)
Lemma bsim_4229_00 : halts (TM_from_str "1RB1LG_1LC0LF_1RF1LD_1LE1RG_1LA1LD_---1RA_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.
