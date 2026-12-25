(* BSIM7_1378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37960251271 ops=23071991 p=12 *)
Lemma bsim_1378_00 : halts (TM_from_str "1RB1RG_1RC1RE_1LD0RB_0LA1LD_---0RF_0RD1LG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23072007). vm_cast_no_check (eq_refl (Some true)). Qed.
