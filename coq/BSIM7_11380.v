(* BSIM7_11380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124165996996026 ops=47139602 p=6 *)
Lemma bsim_11380_00 : halts (TM_from_str "1RB0LA_0LC1RD_1RA1LA_0RE---_1RF0RE_1RG0RE_1LA0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47139618). vm_cast_no_check (eq_refl (Some true)). Qed.
