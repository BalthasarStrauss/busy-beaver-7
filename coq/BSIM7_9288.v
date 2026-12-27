(* BSIM7_9288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198596132598868 ops=41699254 p=8 *)
Lemma bsim_9288_00 : halts (TM_from_str "1RB1LD_1RC1RG_1LA0RB_1RA1RE_1LF0RD_0LD0LF_1RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41699270). vm_cast_no_check (eq_refl (Some true)). Qed.
