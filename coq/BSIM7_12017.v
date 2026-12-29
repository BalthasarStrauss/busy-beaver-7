(* BSIM7_12017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586313291760 ops=30943983 p=12 *)
Lemma bsim_12017_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RG---_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943999). vm_cast_no_check (eq_refl (Some true)). Qed.
