(* BSIM7_17301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116060795488799 ops=24303868 p=12 *)
Lemma bsim_17301_00 : halts (TM_from_str "1RB1LG_1LC1RC_1RA1LD_1LE1RD_1LF0RE_0LB1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24303884). vm_cast_no_check (eq_refl (Some true)). Qed.
