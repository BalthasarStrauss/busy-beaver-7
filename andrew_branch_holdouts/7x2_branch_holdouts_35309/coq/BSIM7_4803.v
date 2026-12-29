(* BSIM7_4803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68719477601 ops=17047576 p=11 *)
Lemma bsim_4803_00 : halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 17047592). vm_cast_no_check (eq_refl (Some true)). Qed.
