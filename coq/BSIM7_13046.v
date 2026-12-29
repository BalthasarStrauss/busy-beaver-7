(* BSIM7_13046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109592829336174 ops=31815762 p=12 *)
Lemma bsim_13046_00 : halts (TM_from_str "1RB0LB_1RC0LG_0RD1RC_1LE0RE_1LF1LC_0RA1LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31815778). vm_cast_no_check (eq_refl (Some true)). Qed.
