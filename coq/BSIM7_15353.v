(* BSIM7_15353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152467658581560 ops=26404927 p=10 *)
Lemma bsim_15353_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_0LE1LB_1RF0RC_1RA1RG_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26404943). vm_cast_no_check (eq_refl (Some true)). Qed.
