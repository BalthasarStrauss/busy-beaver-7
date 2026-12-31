(* BSIM7_17421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38056789275540 ops=24387305 p=12 *)
Lemma bsim_17421_00 : halts (TM_from_str "1RB0RD_0LC1RD_0LD1LC_1LA0LE_1RF1RA_0RG---_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24387321). vm_cast_no_check (eq_refl (Some true)). Qed.
