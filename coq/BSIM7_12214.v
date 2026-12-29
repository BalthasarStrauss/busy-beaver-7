(* BSIM7_12214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24788880292 ops=38451224 p=12 *)
Lemma bsim_12214_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_1LE0RG_1LF0RD_1LB---_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38451240). vm_cast_no_check (eq_refl (Some true)). Qed.
