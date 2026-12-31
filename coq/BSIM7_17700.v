(* BSIM7_17700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38137792757246 ops=20732981 p=12 *)
Lemma bsim_17700_00 : halts (TM_from_str "1RB1LA_1RC0LD_1LA1RF_1LG1LE_0LA0LB_1RC0RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20732997). vm_cast_no_check (eq_refl (Some true)). Qed.
