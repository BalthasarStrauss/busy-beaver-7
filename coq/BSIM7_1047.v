(* BSIM7_1047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=739535178528 ops=86371039 p=12 *)
Lemma bsim_1047_00 : halts (TM_from_str "1RB1LE_1LB1RC_1LE1LD_1RF1LA_0LD0RD_0RG0RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371055). vm_cast_no_check (eq_refl (Some true)). Qed.
