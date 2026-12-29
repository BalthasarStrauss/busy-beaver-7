(* BSIM7_2662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13503913464082 ops=19044163 p=12 *)
Lemma bsim_2662_00 : halts (TM_from_str "1RB1LE_0RC0RB_0LD1RB_1RE1LA_1LF0LG_0LA1LE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 19044179). vm_cast_no_check (eq_refl (Some true)). Qed.
