(* BSIM7_10563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41783265330651 ops=23593630 p=12 *)
Lemma bsim_10563_00 : halts (TM_from_str "1RB1LE_0RC0RG_1RD1RC_1LE1LF_1RF0LE_1LA0RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23593646). vm_cast_no_check (eq_refl (Some true)). Qed.
