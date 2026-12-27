(* BSIM7_3409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=325941706295669 ops=39003715 p=12 *)
Lemma bsim_3409_00 : halts (TM_from_str "1RB0RE_1RC0LB_1RD1LC_1LD1RA_1LF1RE_1LB0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39003731). vm_cast_no_check (eq_refl (Some true)). Qed.
