(* BSIM7_7455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11932272066 ops=332503927 p=12 *)
Lemma bsim_7455_00 : halts (TM_from_str "1RB0RB_1LC0LE_0RD0LB_0RA1RD_1LF1LF_0RC0LG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 332503943). vm_cast_no_check (eq_refl (Some true)). Qed.
