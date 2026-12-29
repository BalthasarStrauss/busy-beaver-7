(* BSIM7_14852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53956669097055 ops=21549890 p=12 *)
Lemma bsim_14852_00 : halts (TM_from_str "1RB0LA_1RC---_0RD0RE_1LE0LF_1RF1RG_0RB1LD_0RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21549906). vm_cast_no_check (eq_refl (Some true)). Qed.
