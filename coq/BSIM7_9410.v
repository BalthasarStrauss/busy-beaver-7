(* BSIM7_9410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145069525209 ops=42277202 p=12 *)
Lemma bsim_9410_00 : halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RE0LG_1RA1LF_0LA1RB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42277218). vm_cast_no_check (eq_refl (Some true)). Qed.
