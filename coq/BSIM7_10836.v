(* BSIM7_10836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299793663893491 ops=45544612 p=12 *)
Lemma bsim_10836_00 : halts (TM_from_str "1RB0RA_1LC0RA_---1LD_0RD1LE_0LF0LC_1LG1RF_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45544628). vm_cast_no_check (eq_refl (Some true)). Qed.
