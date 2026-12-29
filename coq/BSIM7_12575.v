(* BSIM7_12575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42968689993310 ops=40496499 p=8 *)
Lemma bsim_12575_00 : halts (TM_from_str "1RB1LG_1LC1RE_0LF0LD_1LA1RB_0RB1LD_---0RG_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496515). vm_cast_no_check (eq_refl (Some true)). Qed.
