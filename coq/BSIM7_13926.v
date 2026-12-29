(* BSIM7_13926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668952962 ops=23030124 p=12 *)
Lemma bsim_13926_00 : halts (TM_from_str "1RB1LA_0LC1RF_---0LD_1RE0RC_1LA0RD_0RA0LG_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23030140). vm_cast_no_check (eq_refl (Some true)). Qed.
