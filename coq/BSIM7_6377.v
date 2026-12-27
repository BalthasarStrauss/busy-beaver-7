(* BSIM7_6377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1457156005975 ops=20601337 p=6 *)
Lemma bsim_6377_00 : halts (TM_from_str "1RB0RB_1RC0LG_1LD0RA_1LB1LE_0RB1LF_0LG---_1LD0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20601353). vm_cast_no_check (eq_refl (Some true)). Qed.
