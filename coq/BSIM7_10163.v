(* BSIM7_10163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89362741564241 ops=35323819 p=8 *)
Lemma bsim_10163_00 : halts (TM_from_str "1RB0LC_1LA1LD_1RD---_1LE0LE_1RF0LB_0RG0RF_1LB1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35323835). vm_cast_no_check (eq_refl (Some true)). Qed.
