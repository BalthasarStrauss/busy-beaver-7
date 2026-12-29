(* BSIM7_12691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70620946394 ops=29277507 p=12 *)
Lemma bsim_12691_00 : halts (TM_from_str "1RB0LF_1LC1LD_1RD1LC_---1RE_1RG1RA_1RC1LA_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29277523). vm_cast_no_check (eq_refl (Some true)). Qed.
