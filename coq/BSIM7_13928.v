(* BSIM7_13928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41551747211 ops=23033273 p=12 *)
Lemma bsim_13928_00 : halts (TM_from_str "1RB1LG_1LC1RD_0RF0LD_0RE0LF_0LB1RG_---0RG_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23033289). vm_cast_no_check (eq_refl (Some true)). Qed.
