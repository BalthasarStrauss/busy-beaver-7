(* BSIM7_12036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123743352023899 ops=33044055 p=12 *)
Lemma bsim_12036_00 : halts (TM_from_str "1RB1LE_1RC0LA_0RD0RC_1LD1LA_1LF0LA_0LG0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33044071). vm_cast_no_check (eq_refl (Some true)). Qed.
