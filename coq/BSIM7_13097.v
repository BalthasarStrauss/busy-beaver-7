(* BSIM7_13097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25783462457 ops=38527234 p=12 *)
Lemma bsim_13097_00 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RB_1LE---_1LF1RE_1LC1LG_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38527250). vm_cast_no_check (eq_refl (Some true)). Qed.
