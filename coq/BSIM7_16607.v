(* BSIM7_16607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17467464914252 ops=22382604 p=9 *)
Lemma bsim_16607_00 : halts (TM_from_str "1RB0LF_0RC0RB_0LD1RG_1RE---_1LA0LE_1LE1LC_0RE0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22382620). vm_cast_no_check (eq_refl (Some true)). Qed.
