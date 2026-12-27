(* BSIM7_5709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160674171203636 ops=36309915 p=12 *)
Lemma bsim_5709_00 : halts (TM_from_str "1RB0RF_1RC0RD_1LB0RE_1RA1LE_0LD0LE_1RC0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36309931). vm_cast_no_check (eq_refl (Some true)). Qed.
