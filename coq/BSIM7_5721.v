(* BSIM7_5721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65276058735 ops=20907991 p=12 *)
Lemma bsim_5721_00 : halts (TM_from_str "1RB1RA_0LC1LA_1LA1LD_1RE1RF_---1LF_1LE0RG_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20908007). vm_cast_no_check (eq_refl (Some true)). Qed.
