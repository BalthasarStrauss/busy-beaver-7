(* BSIM7_9183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23721103884924 ops=35531529 p=8 *)
Lemma bsim_9183_00 : halts (TM_from_str "1RB1RE_0RC0RG_1LC1RD_1RA0LE_0RF0LD_1LA1LG_1RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35531545). vm_cast_no_check (eq_refl (Some true)). Qed.
