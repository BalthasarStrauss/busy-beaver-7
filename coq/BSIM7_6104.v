(* BSIM7_6104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44064059151 ops=22615131 p=12 *)
Lemma bsim_6104_00 : halts (TM_from_str "1RB1RG_1RC1LC_0LD0RA_0LG1LE_0RB0LF_1LB---_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22615147). vm_cast_no_check (eq_refl (Some true)). Qed.
