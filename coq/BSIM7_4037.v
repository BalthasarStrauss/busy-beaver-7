(* BSIM7_4037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58961526523062 ops=23121288 p=12 *)
Lemma bsim_4037_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0RB_1LE0LC_0LF0LE_0LA1LA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23121304). vm_cast_no_check (eq_refl (Some true)). Qed.
