(* BSIM7_1317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367649327314 ops=2392257 p=12 *)
Lemma bsim_1317_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1LF0LC_1RE1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392273). vm_cast_no_check (eq_refl (Some true)). Qed.
