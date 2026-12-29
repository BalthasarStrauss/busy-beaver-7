(* BSIM7_12908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98870009635696 ops=39196181 p=12 *)
Lemma bsim_12908_00 : halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LB0LE_1RB1LA_1LD1RG_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39196197). vm_cast_no_check (eq_refl (Some true)). Qed.
