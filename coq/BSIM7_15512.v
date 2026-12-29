(* BSIM7_15512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34361655594996 ops=26635325 p=12 *)
Lemma bsim_15512_00 : halts (TM_from_str "1RB0LF_0LC0RB_1RA1LD_1LA1RE_---0RA_1LC0LG_1LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26635341). vm_cast_no_check (eq_refl (Some true)). Qed.
