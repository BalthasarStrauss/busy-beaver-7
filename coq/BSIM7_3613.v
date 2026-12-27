(* BSIM7_3613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52125309485223 ops=39612340 p=12 *)
Lemma bsim_3613_00 : halts (TM_from_str "1RB1LC_1RC1RF_1RD0LC_1LA1LE_0RA1RE_0LF0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39612356). vm_cast_no_check (eq_refl (Some true)). Qed.
