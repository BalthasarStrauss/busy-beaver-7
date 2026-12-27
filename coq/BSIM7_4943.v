(* BSIM7_4943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1612152785468 ops=29858146 p=12 *)
Lemma bsim_4943_00 : halts (TM_from_str "1RB0LD_1RC0RA_1RD1RE_1LA0LE_0RF1LD_1LC0RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29858162). vm_cast_no_check (eq_refl (Some true)). Qed.
