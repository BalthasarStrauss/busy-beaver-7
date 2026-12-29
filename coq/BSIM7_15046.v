(* BSIM7_15046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27366298715712 ops=22563200 p=12 *)
Lemma bsim_15046_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD0RD_1RA1LB_1LF0RD_0LB0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22563216). vm_cast_no_check (eq_refl (Some true)). Qed.
