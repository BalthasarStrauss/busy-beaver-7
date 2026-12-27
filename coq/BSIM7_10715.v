(* BSIM7_10715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64979301989684 ops=44891016 p=10 *)
Lemma bsim_10715_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD0RE_1LE0LG_1LA1RA_0RC0LD_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44891032). vm_cast_no_check (eq_refl (Some true)). Qed.
