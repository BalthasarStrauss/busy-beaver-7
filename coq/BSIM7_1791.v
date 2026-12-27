(* BSIM7_1791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7290704886501 ops=26237441 p=12 *)
Lemma bsim_1791_00 : halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_1RE0LG_0LG0RF_0RE0RA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26237457). vm_cast_no_check (eq_refl (Some true)). Qed.
