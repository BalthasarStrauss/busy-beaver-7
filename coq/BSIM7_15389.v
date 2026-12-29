(* BSIM7_15389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51902573468603 ops=21401238 p=12 *)
Lemma bsim_15389_00 : halts (TM_from_str "1RB0LE_1LC0RD_---0RD_1LA1RD_1LF0LB_1LA1LG_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21401254). vm_cast_no_check (eq_refl (Some true)). Qed.
