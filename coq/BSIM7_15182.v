(* BSIM7_15182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45794989564 ops=26258683 p=12 *)
Lemma bsim_15182_00 : halts (TM_from_str "1RB1RG_1RC1LE_1LD1RA_---0LC_1LB0RF_1RC1RE_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26258699). vm_cast_no_check (eq_refl (Some true)). Qed.
