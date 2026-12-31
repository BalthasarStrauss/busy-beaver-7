(* BSIM7_18809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103579701415901 ops=24953238 p=12 *)
Lemma bsim_18809_00 : halts (TM_from_str "1RB0RF_1RC0RE_1LD1RG_0RA0LE_0LF0LB_1RD0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24953254). vm_cast_no_check (eq_refl (Some true)). Qed.
