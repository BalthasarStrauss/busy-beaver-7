(* BSIM7_15521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31618949312 ops=26686093 p=12 *)
Lemma bsim_15521_00 : halts (TM_from_str "1RB0RC_1LC1LD_1RE1RD_1LB1LE_1RG1LF_0LE1RA_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26686109). vm_cast_no_check (eq_refl (Some true)). Qed.
