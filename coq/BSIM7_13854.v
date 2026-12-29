(* BSIM7_13854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79409608367 ops=22728763 p=12 *)
Lemma bsim_13854_00 : halts (TM_from_str "1RB1LG_1LC1RB_---1LD_0LE1LE_1LA0RF_0LA1RE_0LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22728779). vm_cast_no_check (eq_refl (Some true)). Qed.
