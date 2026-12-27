(* BSIM7_2957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=330460298666018 ops=24406997 p=12 *)
Lemma bsim_2957_00 : halts (TM_from_str "1RB1LF_1LC1RB_0RA0RD_1LE0RD_0LB---_1LG0LF_1LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24407013). vm_cast_no_check (eq_refl (Some true)). Qed.
