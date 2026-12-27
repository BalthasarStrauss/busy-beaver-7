(* BSIM7_7852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1842000243131 ops=32542572 p=8 *)
Lemma bsim_7852_00 : halts (TM_from_str "1RB---_0LC1LB_1RG1LD_0RE0LA_0LB0LF_1LE0RC_1RF0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32542588). vm_cast_no_check (eq_refl (Some true)). Qed.
