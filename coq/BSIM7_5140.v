(* BSIM7_5140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97844899875928 ops=26933874 p=10 *)
Lemma bsim_5140_00 : halts (TM_from_str "1RB0RF_0LC1RG_0RE1LD_1LB1LF_1RA0RD_1RE0LF_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26933890). vm_cast_no_check (eq_refl (Some true)). Qed.
