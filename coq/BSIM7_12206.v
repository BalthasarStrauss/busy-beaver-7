(* BSIM7_12206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96322046968557 ops=38010808 p=12 *)
Lemma bsim_12206_00 : halts (TM_from_str "1RB1LB_1LC1RF_0LD1LC_1RE0LA_1LF1LF_---0RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38010824). vm_cast_no_check (eq_refl (Some true)). Qed.
