(* BSIM7_7541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069889002383133 ops=385773978 p=12 *)
Lemma bsim_7541_00 : halts (TM_from_str "1RB0LE_0LC1RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773994). vm_cast_no_check (eq_refl (Some true)). Qed.
