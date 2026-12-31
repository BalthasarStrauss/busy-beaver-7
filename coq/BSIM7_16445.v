(* BSIM7_16445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6526954799629 ops=21927642 p=8 *)
Lemma bsim_16445_00 : halts (TM_from_str "1RB1LF_1LC1RE_0RA1LD_0LC1LD_1RG0RB_1RF0RA_---1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21927658). vm_cast_no_check (eq_refl (Some true)). Qed.
