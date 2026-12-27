(* BSIM7_6888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74414087494 ops=32307387 p=12 *)
Lemma bsim_6888_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA1LC_1RF1RG_---0RB_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32307403). vm_cast_no_check (eq_refl (Some true)). Qed.
