(* BSIM7_6180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153933031361 ops=33345579 p=12 *)
Lemma bsim_6180_00 : halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_0LE1LC_0LB1LD_0RG0RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33345595). vm_cast_no_check (eq_refl (Some true)). Qed.
