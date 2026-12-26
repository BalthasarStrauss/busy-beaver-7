(* BSIM7_1524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18953245784384 ops=20367112 p=12 *)
Lemma bsim_1524_00 : halts (TM_from_str "1RB1LE_1RC0RD_1LD1RG_0RE1LA_0LF1RF_1RA0LA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20367128). vm_cast_no_check (eq_refl (Some true)). Qed.
