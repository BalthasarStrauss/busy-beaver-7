(* BSIM7_2027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=9375478659 ops=8198761 p=12 *)
Lemma bsim_2027_00 : ~ halts (TM_from_str "1RB1LD_1RC0LE_1LC0LA_0LB1RE_1LF0RA_1LD1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8198777). vm_cast_no_check (eq_refl (Some false)). Qed.
