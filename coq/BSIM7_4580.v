(* BSIM7_4580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187179327505002 ops=28631178 p=12 *)
Lemma bsim_4580_00 : halts (TM_from_str "1RB---_1RC1RB_0RD1RE_0LE0RG_1LF0RA_1RA0LF_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28631194). vm_cast_no_check (eq_refl (Some true)). Qed.
