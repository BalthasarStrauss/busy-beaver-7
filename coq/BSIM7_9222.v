(* BSIM7_9222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76824543371888 ops=41490229 p=6 *)
Lemma bsim_9222_00 : halts (TM_from_str "1RB0LE_1LC1LG_1LB0LD_1RE0LA_1RF0LA_0RC0RF_---1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41490245). vm_cast_no_check (eq_refl (Some true)). Qed.
