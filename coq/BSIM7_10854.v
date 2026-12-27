(* BSIM7_10854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79855299941 ops=45625502 p=12 *)
Lemma bsim_10854_00 : halts (TM_from_str "1RB0LE_1LC1RA_---0LD_1LA1RB_1RF1LA_1RG0RC_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45625518). vm_cast_no_check (eq_refl (Some true)). Qed.
