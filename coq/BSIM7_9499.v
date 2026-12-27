(* BSIM7_9499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74227288956348 ops=42598040 p=12 *)
Lemma bsim_9499_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RD0LC_1LE0RA_0RG1LC_0RE0RB_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598056). vm_cast_no_check (eq_refl (Some true)). Qed.
