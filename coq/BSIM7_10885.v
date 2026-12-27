(* BSIM7_10885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200043146712293 ops=45884188 p=12 *)
Lemma bsim_10885_00 : halts (TM_from_str "1RB0RA_1LC1LF_1RA1LD_0LE0RG_1LB0LF_1LE1LC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45884204). vm_cast_no_check (eq_refl (Some true)). Qed.
