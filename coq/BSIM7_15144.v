(* BSIM7_15144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16940405408471 ops=24105837 p=12 *)
Lemma bsim_15144_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RA1LD_1RB1LE_0RE0LF_0LD0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24105853). vm_cast_no_check (eq_refl (Some true)). Qed.
