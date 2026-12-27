(* BSIM7_10199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109778074840 ops=43592628 p=12 *)
Lemma bsim_10199_00 : halts (TM_from_str "1RB1LG_1LC0LE_---0LD_1LA1RE_0RD0RF_0LG1RF_1RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43592644). vm_cast_no_check (eq_refl (Some true)). Qed.
