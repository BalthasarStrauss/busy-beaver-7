(* BSIM7_1056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=376814517702 ops=91816862 p=12 *)
Lemma bsim_1056_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1RE0LG_1RA0LF_0LB1LE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 91816878). vm_cast_no_check (eq_refl (Some true)). Qed.
