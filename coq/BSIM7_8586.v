(* BSIM7_8586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703472462957 ops=29422123 p=12 *)
Lemma bsim_8586_00 : halts (TM_from_str "1RB0LD_1LC0RA_1RA1LC_1LG1LE_1RF0LA_0RD0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29422139). vm_cast_no_check (eq_refl (Some true)). Qed.
