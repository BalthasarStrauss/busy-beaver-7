(* BSIM7_1895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157440885222371 ops=27419462 p=12 *)
Lemma bsim_1895_00 : halts (TM_from_str "1RB0RF_1LB1RC_1LA0LD_1LE1LD_0LC1RA_---0RG_0RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27419478). vm_cast_no_check (eq_refl (Some true)). Qed.
