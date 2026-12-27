(* BSIM7_11099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109592856365958 ops=31815762 p=12 *)
Lemma bsim_11099_00 : halts (TM_from_str "1RB0LB_1RC0LG_0RD0RE_1LE0RE_1LF1LC_0RA1LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31815778). vm_cast_no_check (eq_refl (Some true)). Qed.
