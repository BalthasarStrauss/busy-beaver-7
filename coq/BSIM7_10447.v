(* BSIM7_10447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=249827963267416 ops=44555238 p=12 *)
Lemma bsim_10447_00 : halts (TM_from_str "1RB0RB_1LC0LB_1RD0LB_---1RE_0RF1RG_1RA1LF_0LD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44555254). vm_cast_no_check (eq_refl (Some true)). Qed.
