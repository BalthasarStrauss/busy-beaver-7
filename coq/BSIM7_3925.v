(* BSIM7_3925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48112884423350 ops=23732540 p=7 *)
Lemma bsim_3925_00 : halts (TM_from_str "1RB0RD_0LC0RA_---1RD_0LE1LD_1RA1LF_1LA1LG_1RA1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23732556). vm_cast_no_check (eq_refl (Some true)). Qed.
