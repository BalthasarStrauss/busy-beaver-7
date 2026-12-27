(* BSIM7_3685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632995 ops=24826835 p=12 *)
Lemma bsim_3685_00 : halts (TM_from_str "1RB1RG_1RC0LE_0RD0LG_1RE0RA_1LB1RF_0LB---_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
