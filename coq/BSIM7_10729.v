(* BSIM7_10729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28423818167985 ops=44931802 p=12 *)
Lemma bsim_10729_00 : halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_0LC0LE_1LA1RE_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44931818). vm_cast_no_check (eq_refl (Some true)). Qed.
