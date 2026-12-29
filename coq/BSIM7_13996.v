(* BSIM7_13996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38883687298 ops=23284828 p=12 *)
Lemma bsim_13996_00 : halts (TM_from_str "1RB1RD_1LC0RE_0RA1LB_1RE1RA_1RF0LC_1LG0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23284844). vm_cast_no_check (eq_refl (Some true)). Qed.
