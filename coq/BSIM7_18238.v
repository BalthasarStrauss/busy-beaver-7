(* BSIM7_18238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39209572727 ops=22292969 p=12 *)
Lemma bsim_18238_00 : halts (TM_from_str "1RB1RD_1LC1RE_0LD1LC_1RA1LE_0RG0LF_1RA1LA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22292985). vm_cast_no_check (eq_refl (Some true)). Qed.
