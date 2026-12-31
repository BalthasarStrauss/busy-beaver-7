(* BSIM7_18347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62260152732 ops=20777341 p=12 *)
Lemma bsim_18347_00 : halts (TM_from_str "1RB1LB_0LC1LE_---1LD_1LA1RG_0RD0LF_1LE1RB_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20777357). vm_cast_no_check (eq_refl (Some true)). Qed.
