(* BSIM7_18814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44190152598662 ops=24982425 p=9 *)
Lemma bsim_18814_00 : halts (TM_from_str "1RB1LG_1RC0LB_0RD0RD_1RE0LF_0RF1RE_1LF1RA_---1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24982441). vm_cast_no_check (eq_refl (Some true)). Qed.
