(* BSIM7_7777.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147279446682661 ops=30293328 p=12 *)
Lemma bsim_7777_00 : halts (TM_from_str "1RB1RE_1RC0RA_1RD---_1LA1RG_0LE1LF_1LA0LF_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293344). vm_cast_no_check (eq_refl (Some true)). Qed.
