(* BSIM7_5898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191313739294728 ops=36935714 p=12 *)
Lemma bsim_5898_00 : halts (TM_from_str "1RB1LD_0RC1RF_0LD1RG_1RE0LD_1LA0RA_1RD0RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36935730). vm_cast_no_check (eq_refl (Some true)). Qed.
