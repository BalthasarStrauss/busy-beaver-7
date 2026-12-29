(* BSIM7_14796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6001434792623 ops=25443633 p=8 *)
Lemma bsim_14796_00 : halts (TM_from_str "1RB0RA_1RC0RD_1LD0RF_1RA0LE_1LD1RE_0RG---_0RB0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25443649). vm_cast_no_check (eq_refl (Some true)). Qed.
