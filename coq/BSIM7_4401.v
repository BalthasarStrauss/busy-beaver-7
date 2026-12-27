(* BSIM7_4401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14660259894801 ops=21261902 p=12 *)
Lemma bsim_4401_00 : halts (TM_from_str "1RB0LF_0RC1RE_1LD1RF_1LB0LD_0RA1LD_1RE0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21261918). vm_cast_no_check (eq_refl (Some true)). Qed.
