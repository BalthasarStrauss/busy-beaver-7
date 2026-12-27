(* BSIM7_4894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29687005889517 ops=23593914 p=12 *)
Lemma bsim_4894_00 : halts (TM_from_str "1RB0LF_1RC1RA_0RD0RB_0LE1LA_1LA1LG_0RD0LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23593930). vm_cast_no_check (eq_refl (Some true)). Qed.
