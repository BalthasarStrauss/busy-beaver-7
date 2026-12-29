(* BSIM7_15501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70742176652285 ops=26586784 p=12 *)
Lemma bsim_15501_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0RE1RB_1RF0RA_1LG0LF_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26586800). vm_cast_no_check (eq_refl (Some true)). Qed.
