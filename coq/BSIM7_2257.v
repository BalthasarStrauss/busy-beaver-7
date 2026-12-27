(* BSIM7_2257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144337203121131 ops=31527282 p=12 *)
Lemma bsim_2257_00 : halts (TM_from_str "1RB0LA_0LC0RD_0RA1LA_1RE0LC_1LA0RF_1LA1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31527298). vm_cast_no_check (eq_refl (Some true)). Qed.
