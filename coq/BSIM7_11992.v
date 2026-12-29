(* BSIM7_11992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20878907238352 ops=27074713 p=12 *)
Lemma bsim_11992_00 : halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LA1LF_1LC0LE_---0LG_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27074729). vm_cast_no_check (eq_refl (Some true)). Qed.
