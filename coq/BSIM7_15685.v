(* BSIM7_15685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57697170298446 ops=27086989 p=12 *)
Lemma bsim_15685_00 : halts (TM_from_str "1RB1RD_1RC1RB_0RD1RG_1LE---_1RF1LF_0LA0LE_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27087005). vm_cast_no_check (eq_refl (Some true)). Qed.
