(* BSIM7_1433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23475714494162 ops=23417339 p=12 *)
Lemma bsim_1433_00 : halts (TM_from_str "1RB1RD_0RC0RD_1LA0RF_1LE1RA_0LF0LE_1RA0LG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417355). vm_cast_no_check (eq_refl (Some true)). Qed.
