(* BSIM7_9296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94932080432918 ops=41707332 p=4 *)
Lemma bsim_9296_00 : halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RF0LE_1LD0LE_0RB1RF_1LF1RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 41707348). vm_cast_no_check (eq_refl (Some true)). Qed.
