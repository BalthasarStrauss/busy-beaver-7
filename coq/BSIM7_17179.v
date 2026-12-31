(* BSIM7_17179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46470369224 ops=23945657 p=12 *)
Lemma bsim_17179_00 : halts (TM_from_str "1RB1LF_1LC1RC_0RG1LD_0LE0LA_1RA1LD_1RB1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23945673). vm_cast_no_check (eq_refl (Some true)). Qed.
