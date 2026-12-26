(* BSIM7_1779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891309119939 ops=26154512 p=12 *)
Lemma bsim_1779_00 : halts (TM_from_str "1RB1LB_0RC1RG_0LD1RD_1RE0LG_1RF---_1LF0RB_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26154528). vm_cast_no_check (eq_refl (Some true)). Qed.
