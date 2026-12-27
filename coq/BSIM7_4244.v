(* BSIM7_4244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184761826656984 ops=31662356 p=12 *)
Lemma bsim_4244_00 : halts (TM_from_str "1RB0LA_0RC1RG_1LD0RE_1LA0RF_0LD0RF_1LD1RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31662372). vm_cast_no_check (eq_refl (Some true)). Qed.
