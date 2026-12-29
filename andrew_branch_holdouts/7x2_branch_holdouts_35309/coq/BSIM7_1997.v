(* BSIM7_1997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=9224303655 ops=8139965 p=12 *)
Lemma bsim_1997_00 : ~ halts (TM_from_str "1RB0LE_1LB0LC_1RA1LD_0LA1RE_1LF0RC_1LD1LG_1LB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8139981). vm_cast_no_check (eq_refl (Some false)). Qed.
