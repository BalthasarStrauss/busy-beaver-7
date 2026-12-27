(* BSIM7_7843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121460624496 ops=32370682 p=12 *)
Lemma bsim_7843_00 : halts (TM_from_str "1RB1RF_0LC1RD_1RE1LD_1LC0LA_1RA1RE_0RB1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32370698). vm_cast_no_check (eq_refl (Some true)). Qed.
