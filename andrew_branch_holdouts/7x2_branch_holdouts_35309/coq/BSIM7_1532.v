(* BSIM7_1532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89122617262 ops=2774091 p=12 *)
Lemma bsim_1532_00 : halts (TM_from_str "1RB---_1RC0LC_1RD0LF_0RE0LE_1RF0RB_1LC0RG_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2774107). vm_cast_no_check (eq_refl (Some true)). Qed.
