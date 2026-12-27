(* BSIM7_5974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22903396266354 ops=29464988 p=12 *)
Lemma bsim_5974_00 : halts (TM_from_str "1RB---_1LC0RG_1LE1RD_1LF1RC_0RD0LD_0LA0LB_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29465004). vm_cast_no_check (eq_refl (Some true)). Qed.
