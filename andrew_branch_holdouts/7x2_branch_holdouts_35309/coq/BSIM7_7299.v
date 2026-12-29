(* BSIM7_7299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1369720763405169 ops=270422668 p=12 *)
Lemma bsim_7299_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE0LF_1LA0LG_0LA---_0LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 270422684). vm_cast_no_check (eq_refl (Some true)). Qed.
