(* BSIM7_4706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65613854305 ops=31296066 p=12 *)
Lemma bsim_4706_00 : halts (TM_from_str "1RB---_0LC1RF_0RF1LD_0LE0LF_1RA1LG_1RB1RC_1LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31296082). vm_cast_no_check (eq_refl (Some true)). Qed.
