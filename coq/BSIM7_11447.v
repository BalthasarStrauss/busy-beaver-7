(* BSIM7_11447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=276968180644 ops=47431620 p=12 *)
Lemma bsim_11447_00 : halts (TM_from_str "1RB1LD_1LC1LF_1LE1RA_0LG0LB_1RE1RF_0LA0RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47431636). vm_cast_no_check (eq_refl (Some true)). Qed.
