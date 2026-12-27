(* BSIM7_7164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88043098451604 ops=29659952 p=12 *)
Lemma bsim_7164_00 : halts (TM_from_str "1RB1RE_0RC---_1LD1LC_1RA0LC_1RF1RG_1RG1RF_1LG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29659968). vm_cast_no_check (eq_refl (Some true)). Qed.
