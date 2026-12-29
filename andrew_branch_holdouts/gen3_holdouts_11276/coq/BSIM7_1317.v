(* BSIM7_1317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18273972011048029 ops=480745200 p=12 *)
Lemma bsim_1317_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480745216). vm_cast_no_check (eq_refl (Some true)). Qed.
