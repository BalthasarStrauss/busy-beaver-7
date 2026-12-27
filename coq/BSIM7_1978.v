(* BSIM7_1978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187179332332422 ops=28631178 p=12 *)
Lemma bsim_1978_00 : halts (TM_from_str "1RB1RE_1RC1RB_0RD1RE_0LE0RA_1LF1RG_1RA0LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28631194). vm_cast_no_check (eq_refl (Some true)). Qed.
