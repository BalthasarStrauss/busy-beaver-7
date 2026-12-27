(* BSIM7_4603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48123876947 ops=31504679 p=12 *)
Lemma bsim_4603_00 : halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE1RF_0LA1LC_1RG0RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31504695). vm_cast_no_check (eq_refl (Some true)). Qed.
