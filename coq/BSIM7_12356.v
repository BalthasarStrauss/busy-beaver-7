(* BSIM7_12356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58162280986140 ops=33114624 p=12 *)
Lemma bsim_12356_00 : halts (TM_from_str "1RB0RC_1LC0RA_0LD0LB_0RE0LF_1RA0LG_0LE0RE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33114640). vm_cast_no_check (eq_refl (Some true)). Qed.
