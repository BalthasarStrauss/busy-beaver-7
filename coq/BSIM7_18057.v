(* BSIM7_18057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25588595072298 ops=21364546 p=12 *)
Lemma bsim_18057_00 : halts (TM_from_str "1RB1LE_1RC1RG_1LD0RF_---1LA_0LA0LE_1RB0LF_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21364562). vm_cast_no_check (eq_refl (Some true)). Qed.
