(* BSIM7_2340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22099213056 ops=32635002 p=12 *)
Lemma bsim_2340_00 : halts (TM_from_str "1RB0LD_0RC0RB_0LD1LE_1LC1RF_1RD1LG_1LD0RF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32635018). vm_cast_no_check (eq_refl (Some true)). Qed.
