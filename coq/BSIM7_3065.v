(* BSIM7_3065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=262032107619464 ops=36691002 p=12 *)
Lemma bsim_3065_00 : halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_0LA1RE_---0RC_0LB1RA_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36691018). vm_cast_no_check (eq_refl (Some true)). Qed.
