(* BSIM7_10549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6203737177887 ops=21695994 p=8 *)
Lemma bsim_10549_00 : halts (TM_from_str "1RB0LA_1RC0LC_0RD1RF_1LE1RA_0LE1LA_0RA0RG_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21696010). vm_cast_no_check (eq_refl (Some true)). Qed.
