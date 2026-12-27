(* BSIM7_7826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94520112722 ops=31793416 p=12 *)
Lemma bsim_7826_00 : halts (TM_from_str "1RB0LG_1LC1RD_1RF1LD_1LA1LE_---0LF_1LB1RG_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31793432). vm_cast_no_check (eq_refl (Some true)). Qed.
