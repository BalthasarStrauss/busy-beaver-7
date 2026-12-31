(* BSIM7_16448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=609740201745 ops=9569712 p=12 *)
Lemma bsim_16448_00 : ~ halts (TM_from_str "1RB1LE_1LC0RA_1RD1LD_1LE0RB_0LB1RF_0LE1LG_---0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 9569728). vm_cast_no_check (eq_refl (Some false)). Qed.
