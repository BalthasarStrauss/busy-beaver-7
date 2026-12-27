(* BSIM7_8233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22100110627 ops=38527234 p=12 *)
Lemma bsim_8233_00 : halts (TM_from_str "1RB1RD_1RC1RD_0LA0RB_1RE---_1LF1RE_1LC1LG_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38527250). vm_cast_no_check (eq_refl (Some true)). Qed.
