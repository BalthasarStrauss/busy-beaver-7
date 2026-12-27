(* BSIM7_10896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95033920100019 ops=45921339 p=12 *)
Lemma bsim_10896_00 : halts (TM_from_str "1RB1LG_0LC0RA_1RE0RD_1LE0LD_0RF1RA_1LD1RC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45921355). vm_cast_no_check (eq_refl (Some true)). Qed.
