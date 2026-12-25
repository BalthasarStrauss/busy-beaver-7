(* BSIM7_1111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22022912662581 ops=21589998 p=12 *)
Lemma bsim_1111_00 : halts (TM_from_str "1RB1RB_1RC0LB_1LD1RE_1RA1LB_---1RF_0RG1RG_0RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21590014). vm_cast_no_check (eq_refl (Some true)). Qed.
