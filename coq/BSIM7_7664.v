(* BSIM7_7664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1295075896221 ops=27242777 p=8 *)
Lemma bsim_7664_00 : halts (TM_from_str "1RB0RA_0RC0RE_1LD1LF_0LE0LC_1RA0LC_1LG---_0RA1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27242793). vm_cast_no_check (eq_refl (Some true)). Qed.
