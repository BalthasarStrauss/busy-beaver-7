(* BSIM7_7215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28953219616022 ops=20451223 p=12 *)
Lemma bsim_7215_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1LD_0LF1RG_1RC---_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20451239). vm_cast_no_check (eq_refl (Some true)). Qed.
