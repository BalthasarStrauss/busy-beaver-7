(* BSIM7_150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70082253149 ops=86030590 p=10 *)
Lemma bsim_150_00 : halts (TM_from_str "1RB1LF_1LC0RE_1LG1LD_1LA0RA_0LD1RE_1LD0LB_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 86030606). vm_cast_no_check (eq_refl (Some true)). Qed.
