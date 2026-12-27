(* BSIM7_10369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106289007468951 ops=44190021 p=12 *)
Lemma bsim_10369_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE0LF_1LA1LG_0LA---_1LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44190037). vm_cast_no_check (eq_refl (Some true)). Qed.
