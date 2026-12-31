(* BSIM7_18159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17420416408940 ops=21167519 p=7 *)
Lemma bsim_18159_00 : halts (TM_from_str "1RB0LE_0RC0RD_1LA1RF_1RC0RA_1LA0LE_1RG---_1RA0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21167535). vm_cast_no_check (eq_refl (Some true)). Qed.
