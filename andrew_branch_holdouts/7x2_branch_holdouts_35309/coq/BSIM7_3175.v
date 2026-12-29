(* BSIM7_3175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23638967763753 ops=26392917 p=12 *)
Lemma bsim_3175_00 : halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1LA_0LF0RF_1RG1LC_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26392933). vm_cast_no_check (eq_refl (Some true)). Qed.
