(* BSIM7_11324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194704748604397 ops=46837117 p=9 *)
Lemma bsim_11324_00 : halts (TM_from_str "1RB1LF_1LC1LB_0LA0LD_0LE1LE_1RA0RE_1RG0LF_1RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46837133). vm_cast_no_check (eq_refl (Some true)). Qed.
