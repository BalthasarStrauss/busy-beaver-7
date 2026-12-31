(* BSIM7_17224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53214054413 ops=21212258 p=12 *)
Lemma bsim_17224_00 : halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RE1LE_0LB1RF_1RG0RB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
