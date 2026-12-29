(* BSIM7_15164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54001589131196 ops=25757836 p=12 *)
Lemma bsim_15164_00 : halts (TM_from_str "1RB0LE_0RC0LA_1RD0LC_0RE0RA_1LF1RG_0LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25757852). vm_cast_no_check (eq_refl (Some true)). Qed.
