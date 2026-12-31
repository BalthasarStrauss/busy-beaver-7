(* BSIM7_16935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6640318391722 ops=23366607 p=12 *)
Lemma bsim_16935_00 : halts (TM_from_str "1RB1RD_1RC---_1LD1RE_1RF0LC_0LD0RA_0RG1LE_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23366623). vm_cast_no_check (eq_refl (Some true)). Qed.
