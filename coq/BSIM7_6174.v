(* BSIM7_6174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85468761941578 ops=32579633 p=12 *)
Lemma bsim_6174_00 : halts (TM_from_str "1RB0LG_0RC1LE_1RD1RG_0LB1LD_1RF---_0LA1LF_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32579649). vm_cast_no_check (eq_refl (Some true)). Qed.
