(* BSIM7_15239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155689136904154 ops=25003223 p=12 *)
Lemma bsim_15239_00 : halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1LE0RE_1RB0LF_1LD1RF_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25003239). vm_cast_no_check (eq_refl (Some true)). Qed.
