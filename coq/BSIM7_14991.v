(* BSIM7_14991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188741554 ops=26164531 p=12 *)
Lemma bsim_14991_00 : halts (TM_from_str "1RB0RB_1LC0LE_1RD0LB_0LE0RA_1RF1LD_1RG---_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.
