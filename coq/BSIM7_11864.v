(* BSIM7_11864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137493586339683 ops=30874881 p=12 *)
Lemma bsim_11864_00 : halts (TM_from_str "1RB0RG_1LC1RD_1LE1RD_1LF0RB_---1LA_0LG1LC_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30874897). vm_cast_no_check (eq_refl (Some true)). Qed.
