(* BSIM7_10403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=265679035612757 ops=44416240 p=8 *)
Lemma bsim_10403_00 : halts (TM_from_str "1RB1LA_1RC0RE_1LD0RG_---1LE_0LF1RF_1RG0LD_0RA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44416256). vm_cast_no_check (eq_refl (Some true)). Qed.
