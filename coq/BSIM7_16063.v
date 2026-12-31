(* BSIM7_16063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27763653751619 ops=22037970 p=8 *)
Lemma bsim_16063_00 : halts (TM_from_str "1RB0RA_1RC1RE_1LD0LC_0RB0LD_1RF---_1RG0LB_1LA1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22037986). vm_cast_no_check (eq_refl (Some true)). Qed.
