(* BSIM7_4895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158190252428 ops=65000952 p=12 *)
Lemma bsim_4895_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RD1LC_1LG1RE_1RA0LF_0RG1LE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
