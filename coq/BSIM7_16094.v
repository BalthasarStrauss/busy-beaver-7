(* BSIM7_16094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38821302210090 ops=20138879 p=12 *)
Lemma bsim_16094_00 : halts (TM_from_str "1RB0RD_1RC1RF_1LD0LA_1RA0LE_1LD0LE_0LF0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20138895). vm_cast_no_check (eq_refl (Some true)). Qed.
