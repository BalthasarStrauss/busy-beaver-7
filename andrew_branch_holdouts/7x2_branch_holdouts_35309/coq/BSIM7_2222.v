(* BSIM7_2222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20337676450 ops=11392961 p=12 *)
Lemma bsim_2222_00 : halts (TM_from_str "1RB---_0LC1RG_0RA0LD_1RE1LC_1LF1LG_1LB0LF_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11392977). vm_cast_no_check (eq_refl (Some true)). Qed.
