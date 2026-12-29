(* BSIM7_4200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746912121 ops=48018839 p=12 *)
Lemma bsim_4200_00 : halts (TM_from_str "1RB1LG_1LC1RB_0RE1LD_1LC1RG_1RF1LF_1LA---_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.
