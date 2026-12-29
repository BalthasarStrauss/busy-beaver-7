(* BSIM7_13831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906722252033 ops=22390210 p=12 *)
Lemma bsim_13831_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LD0LG_1LG1LE_0LD1LF_1LE---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22390226). vm_cast_no_check (eq_refl (Some true)). Qed.
