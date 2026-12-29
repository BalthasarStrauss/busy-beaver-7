(* BSIM7_13441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40138741396 ops=38339208 p=4 *)
Lemma bsim_13441_00 : halts (TM_from_str "1RB1RE_1LC1RD_1LA1LB_0RB0RA_0LD1LF_---1LG_0LC1LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 38339224). vm_cast_no_check (eq_refl (Some true)). Qed.
