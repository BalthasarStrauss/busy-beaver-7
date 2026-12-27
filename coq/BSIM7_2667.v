(* BSIM7_2667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40270067929 ops=34882952 p=12 *)
Lemma bsim_2667_00 : halts (TM_from_str "1RB1RC_1LA1LG_0RA1RD_1LE0LA_---1LF_0LD0LB_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34882968). vm_cast_no_check (eq_refl (Some true)). Qed.
