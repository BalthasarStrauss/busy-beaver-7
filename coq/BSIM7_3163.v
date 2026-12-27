(* BSIM7_3163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=161365221339 ops=4134592 p=4 *)
Lemma bsim_3163_00 : ~ halts (TM_from_str "1RB1LD_0RC1LB_1LD1RF_0LE---_1LG1LA_0RG1RB_0LA0RB") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 4134608). vm_cast_no_check (eq_refl (Some false)). Qed.
