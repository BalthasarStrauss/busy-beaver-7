(* BSIM7_2218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20337676447 ops=11337820 p=12 *)
Lemma bsim_2218_00 : halts (TM_from_str "1RB1LE_1LC1LG_1LD0LC_0LE1RG_0RF0LA_1RD---_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11337836). vm_cast_no_check (eq_refl (Some true)). Qed.
