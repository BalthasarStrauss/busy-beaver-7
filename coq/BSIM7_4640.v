(* BSIM7_4640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39931911617 ops=21212258 p=12 *)
Lemma bsim_4640_00 : halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RE0RB_0LB1RF_1RG1LA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
