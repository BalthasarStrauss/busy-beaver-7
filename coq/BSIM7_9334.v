(* BSIM7_9334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40561901618 ops=41856418 p=12 *)
Lemma bsim_9334_00 : halts (TM_from_str "1RB1RG_1RC1LB_1LD0RE_0RA1LC_1LF1RE_1LF0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41856434). vm_cast_no_check (eq_refl (Some true)). Qed.
