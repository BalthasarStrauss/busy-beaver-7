(* BSIM7_7308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148360115856046 ops=31959645 p=12 *)
Lemma bsim_7308_00 : halts (TM_from_str "1RB0LG_0RC0RA_0RD0RE_1RE1LB_0LF1RD_1LA1LD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31959661). vm_cast_no_check (eq_refl (Some true)). Qed.
