(* BSIM7_7176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129146503580038 ops=31475143 p=12 *)
Lemma bsim_7176_00 : halts (TM_from_str "1RB1LD_1RC0LG_0RD1RF_1LE0RB_1LF0LE_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31475159). vm_cast_no_check (eq_refl (Some true)). Qed.
