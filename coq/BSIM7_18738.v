(* BSIM7_18738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9035253760977 ops=24558333 p=12 *)
Lemma bsim_18738_00 : halts (TM_from_str "1RB1LE_1LC0RF_1LA0RD_0RB1RD_1LF---_1RB0LG_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24558349). vm_cast_no_check (eq_refl (Some true)). Qed.
