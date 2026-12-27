(* BSIM7_11283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169740250814853 ops=46821721 p=8 *)
Lemma bsim_11283_00 : halts (TM_from_str "1RB1LE_0RC1LA_1LD0RE_0LE---_1RG0RF_1LD0LD_1RB1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
