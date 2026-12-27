(* BSIM7_10252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965049572089 ops=43890277 p=12 *)
Lemma bsim_10252_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_1RG0RD_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
