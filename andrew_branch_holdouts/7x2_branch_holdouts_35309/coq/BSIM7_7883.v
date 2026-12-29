(* BSIM7_7883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29390551985 ops=667586250 p=11 *)
Lemma bsim_7883_00 : halts (TM_from_str "1RB---_1RC0RA_1RD0LF_1LE0RG_1RA0LC_0LE1RC_1RC0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 667586266). vm_cast_no_check (eq_refl (Some true)). Qed.
