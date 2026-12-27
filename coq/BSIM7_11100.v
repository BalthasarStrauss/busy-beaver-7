(* BSIM7_11100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27487885848316 ops=32009476 p=12 *)
Lemma bsim_11100_00 : halts (TM_from_str "1RB0LF_1LC1RG_1LA0RD_1RE1LD_0RC1RC_0LA1LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32009492). vm_cast_no_check (eq_refl (Some true)). Qed.
