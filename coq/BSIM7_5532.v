(* BSIM7_5532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70366454109635 ops=21268333 p=10 *)
Lemma bsim_5532_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LA1RE_1RC1LD_1RC1RF_---0RC_0RA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21268349). vm_cast_no_check (eq_refl (Some true)). Qed.
