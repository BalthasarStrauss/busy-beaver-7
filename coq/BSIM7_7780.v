(* BSIM7_7780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146691280171692 ops=30372211 p=12 *)
Lemma bsim_7780_00 : halts (TM_from_str "1RB---_0LC0RG_0RE1RD_1RC1RE_0LF1RA_1LF0LD_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30372227). vm_cast_no_check (eq_refl (Some true)). Qed.
