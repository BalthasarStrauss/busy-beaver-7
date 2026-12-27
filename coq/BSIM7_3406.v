(* BSIM7_3406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112622895423 ops=38979258 p=12 *)
Lemma bsim_3406_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_1RD0RB_1LF1LA_0RG1LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38979274). vm_cast_no_check (eq_refl (Some true)). Qed.
