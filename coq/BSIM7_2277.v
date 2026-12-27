(* BSIM7_2277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13998499918414 ops=31876302 p=12 *)
Lemma bsim_2277_00 : halts (TM_from_str "1RB0LE_1LC0LG_1RD0LB_0LA0RE_1RD1RF_1RG---_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31876318). vm_cast_no_check (eq_refl (Some true)). Qed.
