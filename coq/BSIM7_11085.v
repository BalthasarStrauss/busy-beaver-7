(* BSIM7_11085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73945696911878 ops=30177079 p=12 *)
Lemma bsim_11085_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE0LG_1RF1LE_1RE0LC_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30177095). vm_cast_no_check (eq_refl (Some true)). Qed.
