(* BSIM7_12734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120402629981594 ops=34843233 p=12 *)
Lemma bsim_12734_00 : halts (TM_from_str "1RB1LD_1RC1LG_1RD1RC_0LE0RD_0LF1LF_1LB0RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34843249). vm_cast_no_check (eq_refl (Some true)). Qed.
