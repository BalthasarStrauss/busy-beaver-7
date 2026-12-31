(* BSIM7_18588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51581977050516 ops=23673713 p=12 *)
Lemma bsim_18588_00 : halts (TM_from_str "1RB0LA_0RC1RD_0LD1LE_1LA1RE_1RF---_1RG0RF_0LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23673729). vm_cast_no_check (eq_refl (Some true)). Qed.
