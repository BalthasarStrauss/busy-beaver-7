(* BSIM7_11722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7068884573168 ops=23622468 p=12 *)
Lemma bsim_11722_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1RE1LD_0LA0LF_1LG1LE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23622484). vm_cast_no_check (eq_refl (Some true)). Qed.
