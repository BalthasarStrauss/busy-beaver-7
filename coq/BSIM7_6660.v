(* BSIM7_6660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43389150720 ops=21080065 p=12 *)
Lemma bsim_6660_00 : halts (TM_from_str "1RB0LF_1RC0LA_1LD0RD_---1LE_1LB1RE_1RF1RG_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21080081). vm_cast_no_check (eq_refl (Some true)). Qed.
