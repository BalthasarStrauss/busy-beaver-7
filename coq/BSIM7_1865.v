(* BSIM7_1865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301595346976 ops=27083432 p=12 *)
Lemma bsim_1865_00 : halts (TM_from_str "1RB0LE_0RC0LC_1RD0RF_1LA1RG_1LA0LD_1RA0RF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
