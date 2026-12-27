(* BSIM7_10768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=57157862103258 ops=45175319 p=10 *)
Lemma bsim_10768_00 : ~ halts (TM_from_str "1RB---_0LC0RA_1LE0RD_1RC0RG_0LF0LE_1LG1LE_1RB0LC") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 45175335). vm_cast_no_check (eq_refl (Some false)). Qed.
