(* BSIM7_1444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75577191195074 ops=23533136 p=12 *)
Lemma bsim_1444_00 : halts (TM_from_str "1RB1RD_1RC0RF_1LA0RE_0RG1LE_1RC0LF_1RA1LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23533152). vm_cast_no_check (eq_refl (Some true)). Qed.
