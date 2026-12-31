(* BSIM7_17280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150734139425302 ops=24240888 p=12 *)
Lemma bsim_17280_00 : halts (TM_from_str "1RB0LA_1LC1RD_1LC1LA_1RE0RB_0RA1RF_1RG0LA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24240904). vm_cast_no_check (eq_refl (Some true)). Qed.
