(* BSIM7_11261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294590014569658 ops=46755154 p=12 *)
Lemma bsim_11261_00 : halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RF_0RB1RG_1RD0RF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46755170). vm_cast_no_check (eq_refl (Some true)). Qed.
