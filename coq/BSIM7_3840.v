(* BSIM7_3840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127416893419 ops=28233502 p=8 *)
Lemma bsim_3840_00 : halts (TM_from_str "1RB0LA_1LC1RA_1RD0LD_1LE0RE_1RF1LG_---0RA_0RB0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28233518). vm_cast_no_check (eq_refl (Some true)). Qed.
