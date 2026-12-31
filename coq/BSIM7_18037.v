(* BSIM7_18037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63331091720930 ops=21670019 p=12 *)
Lemma bsim_18037_00 : halts (TM_from_str "1RB0LA_0LC1LE_1RD0LB_0RE1RF_1RF0LA_1LE1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21670035). vm_cast_no_check (eq_refl (Some true)). Qed.
