(* BSIM7_13421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63417567327606 ops=35110996 p=12 *)
Lemma bsim_13421_00 : halts (TM_from_str "1RB1LE_0LC---_1LD1LB_0RA0RF_0LF0LD_1RG1LC_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35111012). vm_cast_no_check (eq_refl (Some true)). Qed.
