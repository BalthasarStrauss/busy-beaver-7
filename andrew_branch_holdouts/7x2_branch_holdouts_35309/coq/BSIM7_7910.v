(* BSIM7_7910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1440739873619 ops=865027205 p=6 *)
Lemma bsim_7910_00 : halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_1LE---_1LA0RB_1RE1RG_0RE1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 865027221). vm_cast_no_check (eq_refl (Some true)). Qed.
