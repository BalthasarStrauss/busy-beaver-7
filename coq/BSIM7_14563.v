(* BSIM7_14563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013449503938 ops=25391964 p=12 *)
Lemma bsim_14563_00 : halts (TM_from_str "1RB0RA_1RC0RG_1RD0LF_0RE1RG_1LB---_0LB1LF_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25391980). vm_cast_no_check (eq_refl (Some true)). Qed.
