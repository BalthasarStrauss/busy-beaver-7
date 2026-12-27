(* BSIM7_8398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136013404008121 ops=39453686 p=12 *)
Lemma bsim_8398_00 : halts (TM_from_str "1RB0LF_1RC---_0RD1RD_1LE0RG_1RA0LC_0RC0LE_0LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39453702). vm_cast_no_check (eq_refl (Some true)). Qed.
