(* BSIM7_13742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13480832486996 ops=20087374 p=12 *)
Lemma bsim_13742_00 : halts (TM_from_str "1RB0LF_1LC1RC_1LD0RC_1LE1LB_1LA0LG_0LB1LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20087390). vm_cast_no_check (eq_refl (Some true)). Qed.
