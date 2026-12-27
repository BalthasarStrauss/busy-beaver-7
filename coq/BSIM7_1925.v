(* BSIM7_1925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142788907350336 ops=27851376 p=12 *)
Lemma bsim_1925_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1RA0RE_1RF0RC_1RA0RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27851392). vm_cast_no_check (eq_refl (Some true)). Qed.
