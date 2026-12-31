(* BSIM7_15764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19132153122010 ops=20725033 p=4 *)
Lemma bsim_15764_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0LE_1RE0RF_1LA1RD_0RG0RC_---1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 20725049). vm_cast_no_check (eq_refl (Some true)). Qed.
