(* BSIM7_12653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54975633829078 ops=25297261 p=10 *)
Lemma bsim_12653_00 : halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0LC0LE_0RB1LD_0RC0RG_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25297277). vm_cast_no_check (eq_refl (Some true)). Qed.
