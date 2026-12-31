(* BSIM7_18620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78710696705 ops=23956809 p=12 *)
Lemma bsim_18620_00 : halts (TM_from_str "1RB1LE_1RC1RA_1LD0LB_0RE0LA_1RF1RG_---1LG_1LF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23956825). vm_cast_no_check (eq_refl (Some true)). Qed.
