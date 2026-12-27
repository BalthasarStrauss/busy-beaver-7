(* BSIM7_11073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24968596377365 ops=28919094 p=7 *)
Lemma bsim_11073_00 : halts (TM_from_str "1RB0RE_0RC0RG_1LD1RB_0LE0LD_1RF0LC_0LG---_1RA1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28919110). vm_cast_no_check (eq_refl (Some true)). Qed.
