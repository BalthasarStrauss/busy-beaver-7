(* BSIM7_1532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47270166557979 ops=20765215 p=7 *)
Lemma bsim_1532_00 : halts (TM_from_str "1RB1LG_1LC1RA_0RD1LD_0LB0LE_1RF0RG_0RC---_0LD1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20765231). vm_cast_no_check (eq_refl (Some true)). Qed.
