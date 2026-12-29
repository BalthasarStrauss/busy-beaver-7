(* BSIM7_2278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17997969770 ops=12632423 p=5 *)
Lemma bsim_2278_00 : halts (TM_from_str "1RB0LA_1RC0RF_1LD1RD_1RB0LE_---0LF_0RA1RG_1LA0RD") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 12632439). vm_cast_no_check (eq_refl (Some true)). Qed.
