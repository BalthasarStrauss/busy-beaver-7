(* BSIM7_5748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907576535412 ops=23539285 p=4 *)
Lemma bsim_5748_00 : halts (TM_from_str "1RB1RD_1LC0RA_1LE0RD_1LC1RC_1LG0LF_1LB---_1RG1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23539301). vm_cast_no_check (eq_refl (Some true)). Qed.
