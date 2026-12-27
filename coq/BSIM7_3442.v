(* BSIM7_3442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131826659982920 ops=39196181 p=12 *)
Lemma bsim_3442_00 : halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LB0LE_1RB1LA_0RD1RG_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39196197). vm_cast_no_check (eq_refl (Some true)). Qed.
