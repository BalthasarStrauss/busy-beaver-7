(* BSIM7_16418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41700180478451 ops=21747861 p=12 *)
Lemma bsim_16418_00 : halts (TM_from_str "1RB1LF_1RC1LA_1RD0RF_1RE0RA_1LB1RG_1RD0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21747877). vm_cast_no_check (eq_refl (Some true)). Qed.
