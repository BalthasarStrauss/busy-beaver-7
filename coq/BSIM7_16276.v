(* BSIM7_16276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5820802661002 ops=20612383 p=7 *)
Lemma bsim_16276_00 : halts (TM_from_str "1RB1RA_0LC0RA_0LE1LD_1LC0LB_1LA1LF_0RD1LG_---0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20612399). vm_cast_no_check (eq_refl (Some true)). Qed.
