(* BSIM7_18821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40790323432339 ops=25066845 p=12 *)
Lemma bsim_18821_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE0LG_1RB1LF_0LE0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25066861). vm_cast_no_check (eq_refl (Some true)). Qed.
