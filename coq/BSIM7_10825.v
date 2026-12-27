(* BSIM7_10825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8473896962965 ops=45454751 p=9 *)
Lemma bsim_10825_00 : halts (TM_from_str "1RB1LC_1LA0RD_0LB0LF_1RE1RA_0RG0RD_0LC0LA_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45454767). vm_cast_no_check (eq_refl (Some true)). Qed.
