(* BSIM7_15471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51240346259 ops=21955135 p=12 *)
Lemma bsim_15471_00 : halts (TM_from_str "1RB0RD_1LC1RA_1RF1LD_1LE1LG_1LC1LA_---0RC_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21955151). vm_cast_no_check (eq_refl (Some true)). Qed.
