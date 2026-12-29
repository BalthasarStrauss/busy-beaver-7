(* BSIM7_2128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=267399095841 ops=8817930 p=8 *)
Lemma bsim_2128_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_0LE0LC_0LA0LF_1LD---_1RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 8817946). vm_cast_no_check (eq_refl (Some true)). Qed.
