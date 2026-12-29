(* BSIM7_13941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66960693737 ops=23095823 p=8 *)
Lemma bsim_13941_00 : halts (TM_from_str "1RB0RC_1LC0RD_1LG0LD_1LE0LF_0RE1RA_0LB1LF_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23095839). vm_cast_no_check (eq_refl (Some true)). Qed.
