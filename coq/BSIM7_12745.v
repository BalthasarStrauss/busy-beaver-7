(* BSIM7_12745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=422212683172116 ops=36313528 p=10 *)
Lemma bsim_12745_00 : halts (TM_from_str "1RB0LF_1RC0RA_0LD0RD_1LA0RE_1LC---_0LG1LA_1RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313544). vm_cast_no_check (eq_refl (Some true)). Qed.
