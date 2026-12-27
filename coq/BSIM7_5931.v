(* BSIM7_5931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95860407571700 ops=22873684 p=11 *)
Lemma bsim_5931_00 : halts (TM_from_str "1RB1LE_1RC1RB_1RD1RF_1LA0RB_---0LF_1LG0LD_1RE0LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 22873700). vm_cast_no_check (eq_refl (Some true)). Qed.
