(* BSIM7_10804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159706303317356 ops=45378260 p=12 *)
Lemma bsim_10804_00 : halts (TM_from_str "1RB1LC_1LC1RE_1RF1LD_0RE0LA_0RF0LB_---1RG_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45378276). vm_cast_no_check (eq_refl (Some true)). Qed.
