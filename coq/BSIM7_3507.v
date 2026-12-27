(* BSIM7_3507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891245347899 ops=25633738 p=12 *)
Lemma bsim_3507_00 : halts (TM_from_str "1RB1RD_1RC1RC_0LD1LA_0RE1LE_1LF0RA_1LG---_1RG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.
