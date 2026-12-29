(* BSIM7_4202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746912122 ops=48018839 p=12 *)
Lemma bsim_4202_00 : halts (TM_from_str "1RB1LG_1LC1RB_1RE1LD_1LC1RG_0RE1LF_---1LA_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.
