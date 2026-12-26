(* BSIM7_1616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25213530722270 ops=24948249 p=10 *)
Lemma bsim_1616_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LE0LE_1RB1LF_0LC1LB_---1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24948265). vm_cast_no_check (eq_refl (Some true)). Qed.
