(* BSIM7_3400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70788491382186 ops=38959393 p=12 *)
Lemma bsim_3400_00 : halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_0LC1RF_1RA---_1LD0RA_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38959409). vm_cast_no_check (eq_refl (Some true)). Qed.
