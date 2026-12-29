(* BSIM7_5085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10780061234 ops=71636916 p=12 *)
Lemma bsim_5085_00 : halts (TM_from_str "1RB---_1LC1LD_0LD0LC_1RE1LG_0RF0LC_1RD1RA_1RF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71636932). vm_cast_no_check (eq_refl (Some true)). Qed.
