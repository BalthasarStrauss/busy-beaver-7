(* BSIM7_4815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=799586917 ops=29054232 p=12 *)
Lemma bsim_4815_00 : ~ halts (TM_from_str "1RB1LG_0LC1LB_1LE1LD_1LB1LA_1RF0RF_0LD0RE_0RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 29054248). vm_cast_no_check (eq_refl (Some false)). Qed.
