(* BSIM7_10110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57358471018 ops=27680381 p=12 *)
Lemma bsim_10110_00 : halts (TM_from_str "1RB1RF_0LC---_1LD1LC_1LE1RC_1RF0RG_1RA0RE_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27680397). vm_cast_no_check (eq_refl (Some true)). Qed.
