(* BSIM7_9852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193429191980967 ops=43129900 p=6 *)
Lemma bsim_9852_00 : halts (TM_from_str "1RB0LF_1RC0RE_1RD0RG_1LE0RA_0RD1LA_1LG1LA_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43129916). vm_cast_no_check (eq_refl (Some true)). Qed.
