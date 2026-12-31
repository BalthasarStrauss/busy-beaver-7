(* BSIM7_18343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11577473203472 ops=20275084 p=9 *)
Lemma bsim_18343_00 : halts (TM_from_str "1RB0LB_0RC0RF_1LD0LE_0LC0RG_1LA1RE_1RA1RD_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20275100). vm_cast_no_check (eq_refl (Some true)). Qed.
