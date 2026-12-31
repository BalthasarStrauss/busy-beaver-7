(* BSIM7_18496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58000056474 ops=22234116 p=12 *)
Lemma bsim_18496_00 : halts (TM_from_str "1RB0RG_1LC1RE_0RD1LB_0RA1RD_1LE0LF_---1RD_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234132). vm_cast_no_check (eq_refl (Some true)). Qed.
