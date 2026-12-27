(* BSIM7_10887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=400391884002 ops=45899050 p=9 *)
Lemma bsim_10887_00 : halts (TM_from_str "1RB1LA_0LC0RA_1RF1LD_1LE---_1LF0LE_1RG0RC_0LB0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45899066). vm_cast_no_check (eq_refl (Some true)). Qed.
