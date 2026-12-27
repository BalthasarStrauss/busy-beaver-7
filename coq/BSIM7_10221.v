(* BSIM7_10221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102196306309 ops=43807062 p=12 *)
Lemma bsim_10221_00 : halts (TM_from_str "1RB1LC_1RC1RB_1LD1LE_---0LE_1LG1RF_0LC0RE_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43807078). vm_cast_no_check (eq_refl (Some true)). Qed.
