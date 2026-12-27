(* BSIM7_7293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49722071058982 ops=30414175 p=12 *)
Lemma bsim_7293_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA0LF_1RA1RG_0RB0LA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30414191). vm_cast_no_check (eq_refl (Some true)). Qed.
