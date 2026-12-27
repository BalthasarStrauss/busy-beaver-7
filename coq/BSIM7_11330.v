(* BSIM7_11330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256042330636221 ops=46852133 p=12 *)
Lemma bsim_11330_00 : halts (TM_from_str "1RB0RA_1LC0LC_1LF0RD_1LG1LE_0LB---_0LD1LB_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46852149). vm_cast_no_check (eq_refl (Some true)). Qed.
