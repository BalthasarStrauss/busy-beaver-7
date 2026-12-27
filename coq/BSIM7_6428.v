(* BSIM7_6428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6091349496398 ops=25968748 p=12 *)
Lemma bsim_6428_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LD0RD_1LA0LE_1LB1LG_1RB0RF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25968764). vm_cast_no_check (eq_refl (Some true)). Qed.
