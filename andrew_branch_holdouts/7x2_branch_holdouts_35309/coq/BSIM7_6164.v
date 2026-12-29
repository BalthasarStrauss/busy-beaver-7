(* BSIM7_6164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86444275162 ops=94596554 p=4 *)
Lemma bsim_6164_00 : halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1LE1RF_0RA0RB_---0RG_1LC1RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 94596570). vm_cast_no_check (eq_refl (Some true)). Qed.
