(* BSIM7_5725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921227775 ops=21212250 p=12 *)
Lemma bsim_5725_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RD1LB_---1RE_0RF0RA_0LB1RG_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212266). vm_cast_no_check (eq_refl (Some true)). Qed.
