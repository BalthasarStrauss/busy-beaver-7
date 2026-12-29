(* BSIM7_12910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130652079139707 ops=39245637 p=12 *)
Lemma bsim_12910_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0LG_1RE0RA_0RF1LC_1LD0RB_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39245653). vm_cast_no_check (eq_refl (Some true)). Qed.
