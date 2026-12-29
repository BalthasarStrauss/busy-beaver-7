(* BSIM7_14033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30923845798686 ops=20226590 p=8 *)
Lemma bsim_14033_00 : halts (TM_from_str "1RB1LB_1RC0LG_1LD1RG_1LF0LE_---1LD_0LA1LB_1RC0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20226606). vm_cast_no_check (eq_refl (Some true)). Qed.
