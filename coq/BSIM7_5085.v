(* BSIM7_5085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109714979229358 ops=21299418 p=12 *)
Lemma bsim_5085_00 : halts (TM_from_str "1RB---_1RC1LE_1LD1LF_1LB0LE_0LC1LD_0LG1RG_0LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21299434). vm_cast_no_check (eq_refl (Some true)). Qed.
