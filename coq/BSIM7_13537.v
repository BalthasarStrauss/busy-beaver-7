(* BSIM7_13537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111470082231104 ops=26226616 p=12 *)
Lemma bsim_13537_00 : halts (TM_from_str "1RB0LA_0RC1RF_0RD0LE_0LE1RA_1LA1LG_1RC1LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26226632). vm_cast_no_check (eq_refl (Some true)). Qed.
