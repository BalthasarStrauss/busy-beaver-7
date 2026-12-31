(* BSIM7_18820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95264226253 ops=25066384 p=12 *)
Lemma bsim_18820_00 : halts (TM_from_str "1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LG_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25066400). vm_cast_no_check (eq_refl (Some true)). Qed.
