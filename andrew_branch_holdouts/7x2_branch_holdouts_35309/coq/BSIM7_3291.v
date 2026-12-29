(* BSIM7_3291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37477960186 ops=29367818 p=12 *)
Lemma bsim_3291_00 : halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE0LG_0RA1LF_1RA0LE_0RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29367834). vm_cast_no_check (eq_refl (Some true)). Qed.
