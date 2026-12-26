(* BSIM7_1748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79799560887 ops=25756746 p=8 *)
Lemma bsim_1748_00 : halts (TM_from_str "1RB1RD_1LC0RB_1RA1LD_1LE1LF_1RB0LE_0LG0RF_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25756762). vm_cast_no_check (eq_refl (Some true)). Qed.
