(* BSIM7_7924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47437690463 ops=970190861 p=12 *)
Lemma bsim_7924_00 : halts (TM_from_str "1RB---_1RC0RG_0LD0RB_0LF1RE_1LF0RA_1RA0LD_0RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 970190877). vm_cast_no_check (eq_refl (Some true)). Qed.
