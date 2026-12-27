(* BSIM7_10985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25560498466835 ops=46473917 p=12 *)
Lemma bsim_10985_00 : halts (TM_from_str "1RB0LF_1RC1RB_0LD0RB_---1LE_1LD0LA_1LG1RE_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46473933). vm_cast_no_check (eq_refl (Some true)). Qed.
