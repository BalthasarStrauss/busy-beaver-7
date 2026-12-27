(* BSIM7_11150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233296601850513 ops=42237420 p=12 *)
Lemma bsim_11150_00 : halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1RE0RG_0LB0LD_0RA1RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42237436). vm_cast_no_check (eq_refl (Some true)). Qed.
