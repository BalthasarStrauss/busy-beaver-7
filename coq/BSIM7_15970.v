(* BSIM7_15970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10483205562736 ops=21471867 p=12 *)
Lemma bsim_15970_00 : halts (TM_from_str "1RB1RG_1RC0RE_1LD0LC_0RE0LC_1RF1LE_0LA1RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471883). vm_cast_no_check (eq_refl (Some true)). Qed.
