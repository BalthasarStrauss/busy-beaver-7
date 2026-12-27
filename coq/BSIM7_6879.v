(* BSIM7_6879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63874934461279 ops=30723911 p=12 *)
Lemma bsim_6879_00 : halts (TM_from_str "1RB---_0RC0RD_1RD0LA_1LE1RB_0LF0LE_1RA0LG_0RG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30723927). vm_cast_no_check (eq_refl (Some true)). Qed.
