(* BSIM7_8604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51632298338189 ops=30992937 p=12 *)
Lemma bsim_8604_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD1LE_1LA1RD_0LF1RB_0LB0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30992953). vm_cast_no_check (eq_refl (Some true)). Qed.
