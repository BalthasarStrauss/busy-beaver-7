(* BSIM7_2408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=261466049982843 ops=33290489 p=12 *)
Lemma bsim_2408_00 : halts (TM_from_str "1RB1LA_1LC0RB_1RD1LD_1LE0LF_1LB0LG_0LA1RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33290505). vm_cast_no_check (eq_refl (Some true)). Qed.
