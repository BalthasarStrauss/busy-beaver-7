(* BSIM7_17466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1818550698768 ops=21841312 p=4 *)
Lemma bsim_17466_00 : halts (TM_from_str "1RB1LF_0RC1RB_1RD1RB_1LD0LE_0LA0RG_0LA0RD_1RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 21841328). vm_cast_no_check (eq_refl (Some true)). Qed.
