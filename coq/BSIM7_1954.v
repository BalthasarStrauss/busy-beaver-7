(* BSIM7_1954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52157509533995 ops=28229155 p=12 *)
Lemma bsim_1954_00 : halts (TM_from_str "1RB1RC_0LA1RF_0RD---_1LE0RG_0LF0LE_1RA1LE_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28229171). vm_cast_no_check (eq_refl (Some true)). Qed.
