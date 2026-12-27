(* BSIM7_3511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60015222671 ops=26099313 p=12 *)
Lemma bsim_3511_00 : halts (TM_from_str "1RB1LB_0LC0LE_0RF1LD_1LA0LF_---1RF_1RG1RC_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26099329). vm_cast_no_check (eq_refl (Some true)). Qed.
