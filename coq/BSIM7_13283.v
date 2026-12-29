(* BSIM7_13283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737471587635 ops=41383984 p=8 *)
Lemma bsim_13283_00 : halts (TM_from_str "1RB1LF_1LC0RA_1LD0LB_1RE1LG_1LC1LA_1RG---_0LE0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384000). vm_cast_no_check (eq_refl (Some true)). Qed.
