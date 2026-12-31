(* BSIM7_18859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735433713565 ops=25172760 p=12 *)
Lemma bsim_18859_00 : halts (TM_from_str "1RB0LF_0LB1LC_1LD0RF_0LE0RE_1LF0LA_1RC1LG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
