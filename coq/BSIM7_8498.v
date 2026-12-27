(* BSIM7_8498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181002184538 ops=40151567 p=12 *)
Lemma bsim_8498_00 : halts (TM_from_str "1RB1RA_1RC0RG_1RD1LA_1LE0RF_---0LD_1LG1RD_1LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40151583). vm_cast_no_check (eq_refl (Some true)). Qed.
