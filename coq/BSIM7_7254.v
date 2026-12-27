(* BSIM7_7254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19059925329137 ops=24846775 p=9 *)
Lemma bsim_7254_00 : halts (TM_from_str "1RB1RD_1RC0LF_1LA1RG_1RA1RE_1LB0RB_0LB0LE_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24846791). vm_cast_no_check (eq_refl (Some true)). Qed.
