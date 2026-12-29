(* BSIM7_12580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98870009635700 ops=40604294 p=12 *)
Lemma bsim_12580_00 : halts (TM_from_str "1RB1RE_1LC1RG_1RA0LD_1RE1LF_0RC0RB_0LB0LF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40604310). vm_cast_no_check (eq_refl (Some true)). Qed.
