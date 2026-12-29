(* BSIM7_1831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1948734533797 ops=6084329 p=12 *)
Lemma bsim_1831_00 : halts (TM_from_str "1RB1LE_0LC---_0RD1RC_1LE1RF_0LA0LE_1LC0RG_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6084345). vm_cast_no_check (eq_refl (Some true)). Qed.
