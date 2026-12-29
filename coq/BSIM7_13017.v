(* BSIM7_13017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78487680365970 ops=27287478 p=12 *)
Lemma bsim_13017_00 : halts (TM_from_str "1RB0LE_1RC0LA_1RD1RF_1LB0RC_1RD0LE_0RB1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27287494). vm_cast_no_check (eq_refl (Some true)). Qed.
