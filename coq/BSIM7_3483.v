(* BSIM7_3483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259453 ops=22307463 p=12 *)
Lemma bsim_3483_00 : halts (TM_from_str "1RB---_1RC1LD_1LB0RB_1RD0LE_1RF1LG_1LB0RE_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307479). vm_cast_no_check (eq_refl (Some true)). Qed.
