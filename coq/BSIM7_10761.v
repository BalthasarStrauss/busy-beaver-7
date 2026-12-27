(* BSIM7_10761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22012885846666 ops=45123948 p=8 *)
Lemma bsim_10761_00 : halts (TM_from_str "1RB0LE_1RC1LA_1LD1RF_1LG1LB_1RC1LC_1RC0RC_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45123964). vm_cast_no_check (eq_refl (Some true)). Qed.
