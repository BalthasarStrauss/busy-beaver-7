(* BSIM7_12565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50056160070 ops=38924851 p=4 *)
Lemma bsim_12565_00 : halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LC1LD_1RF0RC_0RC0RA_1RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 38924867). vm_cast_no_check (eq_refl (Some true)). Qed.
