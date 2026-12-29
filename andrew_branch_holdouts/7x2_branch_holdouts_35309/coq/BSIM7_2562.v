(* BSIM7_2562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16492635970481 ops=17475509 p=12 *)
Lemma bsim_2562_00 : halts (TM_from_str "1RB0LE_0RC0RB_1LD1RB_1LE0LB_0LA0RF_0LF1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17475525). vm_cast_no_check (eq_refl (Some true)). Qed.
