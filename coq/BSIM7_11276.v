(* BSIM7_11276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178227165445111 ops=46821721 p=8 *)
Lemma bsim_11276_00 : halts (TM_from_str "1RB---_0RC1LD_1LA0RF_1LG0LE_0LF0RC_1RG0RD_1RB1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
