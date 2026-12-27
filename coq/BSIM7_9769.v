(* BSIM7_9769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23394984655805 ops=42826335 p=9 *)
Lemma bsim_9769_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LG1LA_1RE1RD_0LA1LB_1LE0LA_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 42826351). vm_cast_no_check (eq_refl (Some true)). Qed.
