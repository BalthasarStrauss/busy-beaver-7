(* BSIM7_1673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1070039699769 ops=4025344 p=12 *)
Lemma bsim_1673_00 : halts (TM_from_str "1RB0LA_1RC0RB_0LD0LF_1RF1LE_---0LA_1LE0RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4025360). vm_cast_no_check (eq_refl (Some true)). Qed.
