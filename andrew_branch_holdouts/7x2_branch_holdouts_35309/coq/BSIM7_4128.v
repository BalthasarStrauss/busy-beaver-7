(* BSIM7_4128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131616472546922 ops=44488959 p=7 *)
Lemma bsim_4128_00 : halts (TM_from_str "1RB0LD_0RC1LE_1LD1RF_1LA1LD_---0RF_1LB1RG_1RF0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44488975). vm_cast_no_check (eq_refl (Some true)). Qed.
