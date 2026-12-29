(* BSIM7_12896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49701414214433 ops=36495535 p=12 *)
Lemma bsim_12896_00 : halts (TM_from_str "1RB0LE_0LC0RF_1LG1RD_0RE0RG_1LA0LE_0RC0RD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36495551). vm_cast_no_check (eq_refl (Some true)). Qed.
