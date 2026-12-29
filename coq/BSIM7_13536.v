(* BSIM7_13536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47285830735922 ops=26171527 p=12 *)
Lemma bsim_13536_00 : halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1RA0RE_1RD0LF_1LE0LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26171543). vm_cast_no_check (eq_refl (Some true)). Qed.
