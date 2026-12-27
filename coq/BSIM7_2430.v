(* BSIM7_2430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102121661069923 ops=33593126 p=12 *)
Lemma bsim_2430_00 : halts (TM_from_str "1RB1LA_0RC1LC_0LD0LE_0LA0LG_1RF1LB_1RD0RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33593142). vm_cast_no_check (eq_refl (Some true)). Qed.
