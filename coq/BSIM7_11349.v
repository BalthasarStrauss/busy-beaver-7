(* BSIM7_11349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1982606526939 ops=46982020 p=5 *)
Lemma bsim_11349_00 : halts (TM_from_str "1RB0LA_0RC1LA_1LD0RB_0LE---_0LA1LF_1LG0LC_1LA0LF") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 46982036). vm_cast_no_check (eq_refl (Some true)). Qed.
