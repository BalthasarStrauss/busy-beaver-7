(* BSIM7_9691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40567237648539 ops=34260384 p=12 *)
Lemma bsim_9691_00 : halts (TM_from_str "1RB1LC_1LC0RD_0LG0LD_1RE1LE_0RF0RB_---0RB_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34260400). vm_cast_no_check (eq_refl (Some true)). Qed.
