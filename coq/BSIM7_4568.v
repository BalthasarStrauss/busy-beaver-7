(* BSIM7_4568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84467678539 ops=26865497 p=12 *)
Lemma bsim_4568_00 : halts (TM_from_str "1RB1LF_1LC1RE_---1LD_0LE1LF_0RF1RB_1LG1RG_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26865513). vm_cast_no_check (eq_refl (Some true)). Qed.
