(* BSIM7_2017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47303502792214 ops=29048989 p=12 *)
Lemma bsim_2017_00 : halts (TM_from_str "1RB0LF_1RC1RA_1RD0RB_0RE1RC_1LE1RA_---0LG_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29049005). vm_cast_no_check (eq_refl (Some true)). Qed.
