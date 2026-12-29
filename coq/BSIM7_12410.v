(* BSIM7_12410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141099044911623 ops=40240034 p=12 *)
Lemma bsim_12410_00 : halts (TM_from_str "1RB1LA_1RC1RE_0RD0RC_1LA1LF_0LA1RD_1LE0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40240050). vm_cast_no_check (eq_refl (Some true)). Qed.
