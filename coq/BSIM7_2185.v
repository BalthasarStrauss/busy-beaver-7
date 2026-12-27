(* BSIM7_2185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19147089623121 ops=30800084 p=8 *)
Lemma bsim_2185_00 : halts (TM_from_str "1RB1LE_1LC0RF_1RD0LB_1RE0LA_0LC1RA_1RB0RG_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30800100). vm_cast_no_check (eq_refl (Some true)). Qed.
