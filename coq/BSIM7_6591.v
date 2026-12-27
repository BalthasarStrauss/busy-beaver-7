(* BSIM7_6591.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6591) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95439229322257 ops=34399110 p=12 *)
Lemma bsim_6591_00 : halts (TM_from_str "1RB1LE_1RC0RB_0LD0LG_1LA1RD_0RF0LF_0RD1LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34399126). vm_cast_no_check (eq_refl (Some true)). Qed.
