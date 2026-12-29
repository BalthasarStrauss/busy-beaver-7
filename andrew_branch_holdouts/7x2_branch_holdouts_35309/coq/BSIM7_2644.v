(* BSIM7_2644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78235263550 ops=18351103 p=12 *)
Lemma bsim_2644_00 : halts (TM_from_str "1RB1RG_1LC1RE_1RD0RD_1RF0LB_1LF---_0RA0LD_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18351119). vm_cast_no_check (eq_refl (Some true)). Qed.
