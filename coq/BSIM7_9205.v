(* BSIM7_9205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29733565762518 ops=39125534 p=8 *)
Lemma bsim_9205_00 : halts (TM_from_str "1RB1LG_0LC1LE_1LA0RD_1LB1RF_---1RD_0RD1RF_1LE0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
