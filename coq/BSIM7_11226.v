(* BSIM7_11226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121505494675084 ops=46615464 p=12 *)
Lemma bsim_11226_00 : halts (TM_from_str "1RB0RA_1LC0RF_0RE0LD_0LB0LG_0LF1RF_1LE1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46615480). vm_cast_no_check (eq_refl (Some true)). Qed.
