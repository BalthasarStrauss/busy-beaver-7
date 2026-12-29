(* BSIM7_14536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158828020238630 ops=24915117 p=12 *)
Lemma bsim_14536_00 : halts (TM_from_str "1RB0LF_1RC0LE_1RD0LB_1RE0RC_1LA1RF_1LC1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24915133). vm_cast_no_check (eq_refl (Some true)). Qed.
