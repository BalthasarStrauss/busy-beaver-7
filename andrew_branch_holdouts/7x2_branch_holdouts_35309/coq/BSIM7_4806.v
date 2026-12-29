(* BSIM7_4806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18939958652 ops=20592557 p=12 *)
Lemma bsim_4806_00 : halts (TM_from_str "1RB1RA_1LC0RG_---0LD_0LE0LF_1RA0RA_1RE1LF_0LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20592573). vm_cast_no_check (eq_refl (Some true)). Qed.
