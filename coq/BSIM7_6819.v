(* BSIM7_6819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26056280057491 ops=23595301 p=12 *)
Lemma bsim_6819_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RE1LD_1LB1LF_0LD0RB_1RG0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23595317). vm_cast_no_check (eq_refl (Some true)). Qed.
