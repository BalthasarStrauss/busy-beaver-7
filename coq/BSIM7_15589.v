(* BSIM7_15589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4298892218377 ops=26156587 p=4 *)
Lemma bsim_15589_00 : halts (TM_from_str "1RB0RF_1RC1LD_1RD1LF_1LE0RC_1LB0LD_1RA1LG_1RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 26156603). vm_cast_no_check (eq_refl (Some true)). Qed.
