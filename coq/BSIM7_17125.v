(* BSIM7_17125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18761542316725 ops=20912733 p=10 *)
Lemma bsim_17125_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD1RC_1LA1RE_0RA0LF_1RA0LC_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20912749). vm_cast_no_check (eq_refl (Some true)). Qed.
