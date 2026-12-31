(* BSIM7_18349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16630396795092 ops=21242240 p=12 *)
Lemma bsim_18349_00 : halts (TM_from_str "1RB0RC_1LC1RA_1LE0LD_1LE1LF_0RB1LA_1LD0LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21242256). vm_cast_no_check (eq_refl (Some true)). Qed.
