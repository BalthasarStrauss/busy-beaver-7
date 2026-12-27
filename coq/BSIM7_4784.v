(* BSIM7_4784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7358826775987 ops=23946529 p=10 *)
Lemma bsim_4784_00 : halts (TM_from_str "1RB1RD_1LC1RA_0RA0RA_1LE0RF_1RC0LD_1LD1RG_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23946545). vm_cast_no_check (eq_refl (Some true)). Qed.
