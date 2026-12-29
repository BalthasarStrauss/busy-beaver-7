(* BSIM7_11875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65666519388 ops=31336656 p=12 *)
Lemma bsim_11875_00 : halts (TM_from_str "1RB1LC_1LC0RA_0RD1LB_1LF1RE_0RA1LF_1RG0LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31336672). vm_cast_no_check (eq_refl (Some true)). Qed.
