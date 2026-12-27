(* BSIM7_10707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=844425299233410 ops=44872380 p=12 *)
Lemma bsim_10707_00 : halts (TM_from_str "1RB0LD_1LC1RE_0RB1LD_0LC0LA_0RF0LE_1RG1RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44872396). vm_cast_no_check (eq_refl (Some true)). Qed.
