(* BSIM7_6774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38428690834953 ops=37596641 p=9 *)
Lemma bsim_6774_00 : halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1RE0LB_1LF0LE_0RA0LE_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37596657). vm_cast_no_check (eq_refl (Some true)). Qed.
