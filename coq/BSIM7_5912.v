(* BSIM7_5912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259456 ops=20653199 p=12 *)
Lemma bsim_5912_00 : halts (TM_from_str "1RB---_1RC1LF_0LD0RB_1RG1LE_0LG1LA_1RF0LD_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20653215). vm_cast_no_check (eq_refl (Some true)). Qed.
