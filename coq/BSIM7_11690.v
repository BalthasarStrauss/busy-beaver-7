(* BSIM7_11690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83332376655400 ops=21201154 p=7 *)
Lemma bsim_11690_00 : halts (TM_from_str "1RB---_0RC0RB_1RD0LF_1RE1LC_0LC1RG_0LC1LE_0RA1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21201170). vm_cast_no_check (eq_refl (Some true)). Qed.
