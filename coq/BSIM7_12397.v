(* BSIM7_12397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29466814741 ops=38793840 p=11 *)
Lemma bsim_12397_00 : halts (TM_from_str "1RB0RD_1RC0LG_1RD1LC_0LE1RA_1LF1LD_---1LB_1RA1RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 38793856). vm_cast_no_check (eq_refl (Some true)). Qed.
