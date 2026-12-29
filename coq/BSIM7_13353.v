(* BSIM7_13353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18473204693886 ops=25869401 p=8 *)
Lemma bsim_13353_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LF1LC_1LA1RG_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25869417). vm_cast_no_check (eq_refl (Some true)). Qed.
