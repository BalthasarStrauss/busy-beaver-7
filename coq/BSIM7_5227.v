(* BSIM7_5227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110183920016929 ops=24821720 p=12 *)
Lemma bsim_5227_00 : halts (TM_from_str "1RB1RE_1LC1RF_1LD1LB_1RA0RG_1RD0RA_0RB0LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24821736). vm_cast_no_check (eq_refl (Some true)). Qed.
