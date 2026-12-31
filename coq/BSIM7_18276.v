(* BSIM7_18276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2361797708035 ops=21108054 p=7 *)
Lemma bsim_18276_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RG1RC_0LF---_1LB1LD_1RF1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21108070). vm_cast_no_check (eq_refl (Some true)). Qed.
