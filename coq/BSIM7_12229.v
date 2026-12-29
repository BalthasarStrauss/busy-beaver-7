(* BSIM7_12229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91339088654943 ops=39287062 p=12 *)
Lemma bsim_12229_00 : halts (TM_from_str "1RB1LE_1LC0RA_1RA0LD_1LB0LD_0LF1RF_---0RG_0RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39287078). vm_cast_no_check (eq_refl (Some true)). Qed.
