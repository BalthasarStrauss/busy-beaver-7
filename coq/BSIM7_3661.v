(* BSIM7_3661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27832399215336 ops=21876989 p=12 *)
Lemma bsim_3661_00 : halts (TM_from_str "1RB0RD_0RC1RF_1LD0LG_0LE1LC_1LA0RA_0RB0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21877005). vm_cast_no_check (eq_refl (Some true)). Qed.
