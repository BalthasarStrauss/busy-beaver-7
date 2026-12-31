(* BSIM7_18129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29902539161 ops=21437704 p=12 *)
Lemma bsim_18129_00 : halts (TM_from_str "1RB1LF_1LC0RC_1LD1LA_0LE1LG_1RF1LE_1LC0RB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21437720). vm_cast_no_check (eq_refl (Some true)). Qed.
