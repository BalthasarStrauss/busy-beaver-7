(* BSIM7_8180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165543144213396 ops=38038095 p=12 *)
Lemma bsim_8180_00 : halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_---1RE_1RG0RF_1RA1RE_1LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38038111). vm_cast_no_check (eq_refl (Some true)). Qed.
