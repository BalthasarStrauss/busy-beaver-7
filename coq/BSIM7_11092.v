(* BSIM7_11092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84061458689 ops=31033379 p=12 *)
Lemma bsim_11092_00 : halts (TM_from_str "1RB0RF_1LB1RC_0RE1LD_1LC1LE_0LD1RA_0RG1RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
