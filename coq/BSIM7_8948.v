(* BSIM7_8948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131851120475729 ops=41165069 p=11 *)
Lemma bsim_8948_00 : halts (TM_from_str "1RB1RA_1LC1LG_---0LD_0LE1LF_1RE1RB_1RF0LB_1RG0RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 41165085). vm_cast_no_check (eq_refl (Some true)). Qed.
