(* BSIM7_4774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=245235386579590 ops=58791689 p=12 *)
Lemma bsim_4774_00 : halts (TM_from_str "1RB0LA_1LC1RE_---0LD_1LA1RG_0LF0RC_1RD0RF_1RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58791705). vm_cast_no_check (eq_refl (Some true)). Qed.
