(* BSIM7_13541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10122822449326 ops=26492178 p=10 *)
Lemma bsim_13541_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD1RA_1LE---_1LA1RF_1LG0RD_0LA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26492194). vm_cast_no_check (eq_refl (Some true)). Qed.
