(* BSIM7_13152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23607599464431 ops=24560295 p=12 *)
Lemma bsim_13152_00 : halts (TM_from_str "1RB0LF_1RC1LD_1RD0RA_1RE1LG_0LF0RB_0LA1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24560311). vm_cast_no_check (eq_refl (Some true)). Qed.
