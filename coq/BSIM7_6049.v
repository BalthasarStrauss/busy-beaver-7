(* BSIM7_6049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53790803796271 ops=37276531 p=12 *)
Lemma bsim_6049_00 : halts (TM_from_str "1RB0LA_1RC0RG_1LD0RB_1LA1LE_0RF0RD_---0LC_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37276547). vm_cast_no_check (eq_refl (Some true)). Qed.
