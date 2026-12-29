(* BSIM7_13068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47450688606148 ops=34366631 p=12 *)
Lemma bsim_13068_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RE0RD_0RB0LE_1LA1RF_0RE1RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34366647). vm_cast_no_check (eq_refl (Some true)). Qed.
