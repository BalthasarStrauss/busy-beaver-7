(* BSIM7_4738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3989518601 ops=56977823 p=12 *)
Lemma bsim_4738_00 : ~ halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA1LG_0RB1LA_0LA0LE_0RD---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 56977839). vm_cast_no_check (eq_refl (Some false)). Qed.
