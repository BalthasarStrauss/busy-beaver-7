(* BSIM7_8968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90131574871726 ops=41217988 p=10 *)
Lemma bsim_8968_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_1RE0LE_1LF1LE_0LA1LF_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41218004). vm_cast_no_check (eq_refl (Some true)). Qed.
