(* BSIM7_9181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=245109240082588 ops=35069479 p=10 *)
Lemma bsim_9181_00 : halts (TM_from_str "1RB0LB_1RC1RG_1LD0LF_1LE0LD_1RF0RA_1RA0RE_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35069495). vm_cast_no_check (eq_refl (Some true)). Qed.
