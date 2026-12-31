(* BSIM7_18350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44263214065628 ops=21296734 p=8 *)
Lemma bsim_18350_00 : halts (TM_from_str "1RB---_0LC1LG_0LE1LD_1LC0RD_1RF1LA_0RF1RD_0RC1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21296750). vm_cast_no_check (eq_refl (Some true)). Qed.
