(* BSIM7_10802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55077560445 ops=45366717 p=9 *)
Lemma bsim_10802_00 : halts (TM_from_str "1RB0LB_1LC0LD_---1LA_1RE1LD_0RG0RF_1RG1RF_1LA1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45366733). vm_cast_no_check (eq_refl (Some true)). Qed.
