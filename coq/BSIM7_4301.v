(* BSIM7_4301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76016631808036 ops=24148635 p=12 *)
Lemma bsim_4301_00 : halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA0RE_1RC---_0LG0LE_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24148651). vm_cast_no_check (eq_refl (Some true)). Qed.
