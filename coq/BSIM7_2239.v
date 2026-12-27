(* BSIM7_2239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106894806213717 ops=31431120 p=10 *)
Lemma bsim_2239_00 : halts (TM_from_str "1RB1RC_1RC1RG_0RD0LF_1LE0RA_1LC1RA_1RB0LF_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.
