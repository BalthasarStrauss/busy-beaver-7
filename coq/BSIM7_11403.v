(* BSIM7_11403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163634331592 ops=47225503 p=12 *)
Lemma bsim_11403_00 : halts (TM_from_str "1RB1LG_1RC1RE_1LD1RG_1LE0LD_1RF0LD_0RA0LB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47225519). vm_cast_no_check (eq_refl (Some true)). Qed.
