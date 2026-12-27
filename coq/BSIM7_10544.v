(* BSIM7_10544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78491384404830 ops=21299747 p=12 *)
Lemma bsim_10544_00 : halts (TM_from_str "1RB0LA_1LC0RF_0RD0LD_1LB1RE_0LA1RA_0RC1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21299763). vm_cast_no_check (eq_refl (Some true)). Qed.
