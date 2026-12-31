(* BSIM7_16065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121213372400 ops=22268977 p=11 *)
Lemma bsim_16065_00 : halts (TM_from_str "1RB0RF_1LC1RA_1LD1LC_0RE0LC_---1RB_1RG1LD_0RB0RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 22268993). vm_cast_no_check (eq_refl (Some true)). Qed.
