(* BSIM7_8299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159749010392053 ops=39012674 p=10 *)
Lemma bsim_8299_00 : halts (TM_from_str "1RB---_1RC1RG_0RD0RE_0LE0LC_0LF0RF_1RA1LB_1LG0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39012690). vm_cast_no_check (eq_refl (Some true)). Qed.
