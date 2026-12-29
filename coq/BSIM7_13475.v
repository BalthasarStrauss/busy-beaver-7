(* BSIM7_13475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33523212345713 ops=20383502 p=12 *)
Lemma bsim_13475_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LB_1RB1RA_1LF1LG_0LB1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383518). vm_cast_no_check (eq_refl (Some true)). Qed.
