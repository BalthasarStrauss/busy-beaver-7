(* BSIM7_9613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9025201248161 ops=24600123 p=5 *)
Lemma bsim_9613_00 : halts (TM_from_str "1RB0RF_1RC1RA_0LD1LE_1LF1LE_1LG1LC_0RB0LD_1RA---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 24600139). vm_cast_no_check (eq_refl (Some true)). Qed.
