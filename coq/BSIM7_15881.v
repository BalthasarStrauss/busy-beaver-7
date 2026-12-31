(* BSIM7_15881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301641204477 ops=24246707 p=12 *)
Lemma bsim_15881_00 : halts (TM_from_str "1RB---_1LC0LE_1LF0RD_1LF0RE_1RD0LA_0LG0RG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
