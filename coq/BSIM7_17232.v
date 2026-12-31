(* BSIM7_17232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46043307011646 ops=22045177 p=12 *)
Lemma bsim_17232_00 : halts (TM_from_str "1RB1LB_1LC0LB_1RE1RD_1RG0LA_1LA0RF_1RC1LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22045193). vm_cast_no_check (eq_refl (Some true)). Qed.
