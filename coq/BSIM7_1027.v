(* BSIM7_1027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66720133669273 ops=38400412 p=12 *)
Lemma bsim_1027_00 : halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RE_0RA1RF_0RG---_0LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38400428). vm_cast_no_check (eq_refl (Some true)). Qed.
