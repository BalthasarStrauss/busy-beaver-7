(* BSIM7_9332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35149080423 ops=41848770 p=3 *)
Lemma bsim_9332_00 : halts (TM_from_str "1RB0RF_1LC1RG_0LE0RD_1LE1LD_1RF0LD_1RB0RC_---0RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 41848786). vm_cast_no_check (eq_refl (Some true)). Qed.
