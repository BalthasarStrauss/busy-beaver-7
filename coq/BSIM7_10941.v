(* BSIM7_10941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=238670763668939 ops=46217144 p=12 *)
Lemma bsim_10941_00 : halts (TM_from_str "1RB1RE_1LC1RF_0LD1LB_1LE1LC_0RA0LF_1LG0RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46217160). vm_cast_no_check (eq_refl (Some true)). Qed.
