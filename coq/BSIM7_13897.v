(* BSIM7_13897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39002137270625 ops=22886025 p=12 *)
Lemma bsim_13897_00 : halts (TM_from_str "1RB1LB_1RC1LG_1LD0RA_1LF1LE_0LD0LE_0LA---_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22886041). vm_cast_no_check (eq_refl (Some true)). Qed.
