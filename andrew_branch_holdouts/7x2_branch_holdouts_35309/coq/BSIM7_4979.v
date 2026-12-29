(* BSIM7_4979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638085739825 ops=70668036 p=12 *)
Lemma bsim_4979_00 : halts (TM_from_str "1RB0LA_0RC0RE_0LD1RF_1LE0RG_---0LA_1RD1LE_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
