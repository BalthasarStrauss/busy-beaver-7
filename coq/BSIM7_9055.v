(* BSIM7_9055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15907461415272 ops=41416268 p=12 *)
Lemma bsim_9055_00 : halts (TM_from_str "1RB0LF_1RC0RA_0RD1RA_0RE1RD_1LF0RF_1LA1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41416284). vm_cast_no_check (eq_refl (Some true)). Qed.
