(* BSIM7_3789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37414557267 ops=32458013 p=12 *)
Lemma bsim_3789_00 : halts (TM_from_str "1RB---_1RC1LB_1LD1RF_1LE1RD_1LE0LB_1RG0RD_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458029). vm_cast_no_check (eq_refl (Some true)). Qed.
