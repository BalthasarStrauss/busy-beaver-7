(* BSIM7_11410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=377929170907916 ops=47265807 p=12 *)
Lemma bsim_11410_00 : halts (TM_from_str "1RB---_0RC0RG_1RD0LA_0LE0RB_1LG0LF_0LG1RA_1RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47265823). vm_cast_no_check (eq_refl (Some true)). Qed.
