(* BSIM7_6782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11079176167 ops=201026915 p=12 *)
Lemma bsim_6782_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_1LE0RF_1LA1LD_1LE1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 201026931). vm_cast_no_check (eq_refl (Some true)). Qed.
