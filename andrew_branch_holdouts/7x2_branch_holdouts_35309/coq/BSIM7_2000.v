(* BSIM7_2000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=9224303667 ops=8139966 p=12 *)
Lemma bsim_2000_00 : ~ halts (TM_from_str "1RB0LE_1LB0LC_1RA1LD_0LA1RE_1LF0RC_1LD0LG_1LB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8139982). vm_cast_no_check (eq_refl (Some false)). Qed.
