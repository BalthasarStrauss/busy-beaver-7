(* BSIM7_14843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31112478051339 ops=20736999 p=12 *)
Lemma bsim_14843_00 : halts (TM_from_str "1RB1LC_1LA1LF_0LD---_1RE0LE_1LD1LB_1RG0RA_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20737015). vm_cast_no_check (eq_refl (Some true)). Qed.
