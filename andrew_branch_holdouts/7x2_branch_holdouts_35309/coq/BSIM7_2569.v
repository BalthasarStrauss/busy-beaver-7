(* BSIM7_2569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7632218613159 ops=17753489 p=12 *)
Lemma bsim_2569_00 : halts (TM_from_str "1RB---_1LC0RC_1RE1LD_1RB1LF_1RB0RG_1LD0LF_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17753505). vm_cast_no_check (eq_refl (Some true)). Qed.
