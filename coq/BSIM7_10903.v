(* BSIM7_10903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172612646564556 ops=45954609 p=10 *)
Lemma bsim_10903_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0RC_1LC1RD_1LF0LA_0LB0LG_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45954625). vm_cast_no_check (eq_refl (Some true)). Qed.
