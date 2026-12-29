(* BSIM7_13215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53189765032857 ops=33121665 p=12 *)
Lemma bsim_13215_00 : halts (TM_from_str "1RB0LD_1RC0RC_1LA0RB_1LG0LE_0LF---_1RG0LD_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33121681). vm_cast_no_check (eq_refl (Some true)). Qed.
