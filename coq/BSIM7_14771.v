(* BSIM7_14771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12653467131604 ops=22864931 p=12 *)
Lemma bsim_14771_00 : halts (TM_from_str "1RB0LC_1RC0RC_1LD0RG_1LG0RE_---1RF_1RD0RB_0LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22864947). vm_cast_no_check (eq_refl (Some true)). Qed.
