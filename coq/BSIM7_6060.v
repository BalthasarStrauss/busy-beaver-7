(* BSIM7_6060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132905823150336 ops=37421831 p=7 *)
Lemma bsim_6060_00 : halts (TM_from_str "1RB0LF_1LC0LB_1RD0RC_1RE1LE_1LF1RG_1RE1LA_---0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37421847). vm_cast_no_check (eq_refl (Some true)). Qed.
