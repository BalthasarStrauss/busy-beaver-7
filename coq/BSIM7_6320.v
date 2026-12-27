(* BSIM7_6320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5089756024274 ops=29963270 p=8 *)
Lemma bsim_6320_00 : halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_0LB0LE_0LF1LF_1LA0RG_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963286). vm_cast_no_check (eq_refl (Some true)). Qed.
