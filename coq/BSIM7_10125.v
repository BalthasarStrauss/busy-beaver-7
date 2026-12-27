(* BSIM7_10125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152616973959 ops=30306849 p=12 *)
Lemma bsim_10125_00 : halts (TM_from_str "1RB0LD_1LC0LG_1RA1LC_---1LE_1RF1LB_0RG0RF_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306865). vm_cast_no_check (eq_refl (Some true)). Qed.
