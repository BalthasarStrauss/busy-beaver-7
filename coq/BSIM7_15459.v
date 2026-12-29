(* BSIM7_15459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28625063727097 ops=20838232 p=12 *)
Lemma bsim_15459_00 : halts (TM_from_str "1RB0LF_1LC1LD_1RF1LD_1LE0LG_1LB0RE_---1RE_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20838248). vm_cast_no_check (eq_refl (Some true)). Qed.
