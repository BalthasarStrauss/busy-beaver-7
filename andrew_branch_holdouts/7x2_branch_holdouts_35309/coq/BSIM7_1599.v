(* BSIM7_1599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1095395962677 ops=3261223 p=9 *)
Lemma bsim_1599_00 : halts (TM_from_str "1RB0LA_1RC0RG_1LD0RE_0LG1LA_---1RF_1RG0LC_1RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 3261239). vm_cast_no_check (eq_refl (Some true)). Qed.
