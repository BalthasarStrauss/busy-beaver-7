(* BSIM7_5712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=351843947382813 ops=36313528 p=10 *)
Lemma bsim_5712_00 : halts (TM_from_str "1RB0LE_1RC0LC_1LD1RF_1RA1LD_0LG1LA_0RA---_1RA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313544). vm_cast_no_check (eq_refl (Some true)). Qed.
