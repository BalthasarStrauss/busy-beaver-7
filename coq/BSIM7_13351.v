(* BSIM7_13351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66082032306643 ops=25720342 p=8 *)
Lemma bsim_13351_00 : halts (TM_from_str "1RB---_1RC1RD_0RD1RG_1LE1RA_0LF0LE_1RC0LD_0RF0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25720358). vm_cast_no_check (eq_refl (Some true)). Qed.
