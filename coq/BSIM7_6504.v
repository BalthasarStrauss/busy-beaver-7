(* BSIM7_6504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20897163557326 ops=22671043 p=12 *)
Lemma bsim_6504_00 : halts (TM_from_str "1RB1RF_0RC1RE_1RD1RF_1LE0LE_1RA0LD_0LB0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22671059). vm_cast_no_check (eq_refl (Some true)). Qed.
