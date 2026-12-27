(* BSIM7_9230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29733572575203 ops=41514159 p=8 *)
Lemma bsim_9230_00 : halts (TM_from_str "1RB1LE_0RC1RE_1RD0LA_1LB1RF_0LA1LE_1RG0RD_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514175). vm_cast_no_check (eq_refl (Some true)). Qed.
