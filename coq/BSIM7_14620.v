(* BSIM7_14620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57275709143 ops=25492157 p=12 *)
Lemma bsim_14620_00 : halts (TM_from_str "1RB1RF_0LC1RG_---1LD_1LE0LA_0LF1LB_0RA1LD_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25492173). vm_cast_no_check (eq_refl (Some true)). Qed.
