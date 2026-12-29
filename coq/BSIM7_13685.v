(* BSIM7_13685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33523221070171 ops=20383502 p=12 *)
Lemma bsim_13685_00 : halts (TM_from_str "1RB1RD_1LC0RA_1LD0LB_1RB0LE_1LF0LG_0LB1LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383518). vm_cast_no_check (eq_refl (Some true)). Qed.
