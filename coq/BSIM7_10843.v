(* BSIM7_10843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146650913258051 ops=45567379 p=10 *)
Lemma bsim_10843_00 : halts (TM_from_str "1RB1RA_0LC0RB_1LA0LD_1LE0RD_1LC0LF_1LG0RG_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45567395). vm_cast_no_check (eq_refl (Some true)). Qed.
