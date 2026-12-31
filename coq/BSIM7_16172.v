(* BSIM7_16172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28633842771366 ops=20715606 p=12 *)
Lemma bsim_16172_00 : halts (TM_from_str "1RB1RC_1LC1LG_0RD1RA_1LE0RG_0LF---_1RA0LB_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20715622). vm_cast_no_check (eq_refl (Some true)). Qed.
