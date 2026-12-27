(* BSIM7_2291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=717121965438 ops=31952294 p=6 *)
Lemma bsim_2291_00 : halts (TM_from_str "1RB1RC_0LA1LC_1LD0RE_1RA1LE_1RF1LG_---0RD_0LD0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31952310). vm_cast_no_check (eq_refl (Some true)). Qed.
