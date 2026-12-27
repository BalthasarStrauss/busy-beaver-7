(* BSIM7_2069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8930068674032 ops=29626161 p=4 *)
Lemma bsim_2069_00 : halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0LE0RG_0LC1RB_0RB1RA_1RD1LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 29626177). vm_cast_no_check (eq_refl (Some true)). Qed.
