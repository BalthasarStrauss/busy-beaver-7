(* BSIM7_15515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106920205269132 ops=26669690 p=12 *)
Lemma bsim_15515_00 : halts (TM_from_str "1RB1LD_0RC0LG_1LD0RB_0LE0LA_1RC0LF_0RB0LB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26669706). vm_cast_no_check (eq_refl (Some true)). Qed.
