(* BSIM7_2243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5443401429141 ops=11783505 p=12 *)
Lemma bsim_2243_00 : halts (TM_from_str "1RB1RF_1RC0LE_1RD1RF_1RE0RG_1LB1LE_1RA0RB_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11783521). vm_cast_no_check (eq_refl (Some true)). Qed.
