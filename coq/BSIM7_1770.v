(* BSIM7_1770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83808189137 ops=26021212 p=8 *)
Lemma bsim_1770_00 : halts (TM_from_str "1RB0RB_0LC1RF_1RE1RD_1RC0LE_1LF1LD_1RG0LA_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26021228). vm_cast_no_check (eq_refl (Some true)). Qed.
