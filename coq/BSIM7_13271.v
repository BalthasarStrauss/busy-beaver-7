(* BSIM7_13271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737471587688 ops=40590278 p=10 *)
Lemma bsim_13271_00 : halts (TM_from_str "1RB---_0LC0RE_1LF1LD_1RE1LA_1LF0RD_1LG0LE_0LA1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40590294). vm_cast_no_check (eq_refl (Some true)). Qed.
