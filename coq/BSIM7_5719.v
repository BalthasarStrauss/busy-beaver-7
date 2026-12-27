(* BSIM7_5719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89705212819901 ops=20461079 p=12 *)
Lemma bsim_5719_00 : halts (TM_from_str "1RB0LF_0RC1LE_1LD0RA_1LB---_1LA0LA_0RE0LG_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20461095). vm_cast_no_check (eq_refl (Some true)). Qed.
