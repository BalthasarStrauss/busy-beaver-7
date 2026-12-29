(* BSIM7_12361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20855292141 ops=33993074 p=12 *)
Lemma bsim_12361_00 : halts (TM_from_str "1RB0LB_0RC0LC_1LD0RA_0LE---_1LG1LF_0RA1LF_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33993090). vm_cast_no_check (eq_refl (Some true)). Qed.
