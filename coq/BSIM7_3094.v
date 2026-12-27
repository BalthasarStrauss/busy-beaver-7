(* BSIM7_3094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305590991429572 ops=37046488 p=12 *)
Lemma bsim_3094_00 : halts (TM_from_str "1RB1LF_1LC1LA_1LD0RD_1RE1LE_0LB1RF_0LG0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046504). vm_cast_no_check (eq_refl (Some true)). Qed.
