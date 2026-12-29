(* BSIM7_4413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108724249518781 ops=51975275 p=12 *)
Lemma bsim_4413_00 : halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1LA1LF_1RA1RG_0LF0LD_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51975291). vm_cast_no_check (eq_refl (Some true)). Qed.
