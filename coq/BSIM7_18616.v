(* BSIM7_18616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18179112539584 ops=23925059 p=12 *)
Lemma bsim_18616_00 : halts (TM_from_str "1RB0LG_1RC---_0RD0RC_0LE1LB_1LF1RE_0LA1LG_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23925075). vm_cast_no_check (eq_refl (Some true)). Qed.
