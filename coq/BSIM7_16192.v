(* BSIM7_16192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34308117134 ops=20767390 p=6 *)
Lemma bsim_16192_00 : halts (TM_from_str "1RB1RF_1LC0RD_1RD0LB_1LB0RE_1RA0LE_0RG0RB_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20767406). vm_cast_no_check (eq_refl (Some true)). Qed.
