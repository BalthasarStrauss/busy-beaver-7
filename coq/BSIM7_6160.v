(* BSIM7_6160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77185944046993 ops=30997242 p=7 *)
Lemma bsim_6160_00 : halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_---0LE_1RA1RF_1RE0RE_1RB0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30997258). vm_cast_no_check (eq_refl (Some true)). Qed.
