(* BSIM7_4742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125100105225766 ops=57320814 p=12 *)
Lemma bsim_4742_00 : halts (TM_from_str "1RB1RD_1LC1RE_1RD1LB_0RA1LE_0LF0LC_1RF0RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57320830). vm_cast_no_check (eq_refl (Some true)). Qed.
