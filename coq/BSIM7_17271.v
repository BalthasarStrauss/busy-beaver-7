(* BSIM7_17271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30973379853 ops=24194466 p=12 *)
Lemma bsim_17271_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1RD_1RA1LD_1LF1LA_1RG0RB_0LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24194482). vm_cast_no_check (eq_refl (Some true)). Qed.
