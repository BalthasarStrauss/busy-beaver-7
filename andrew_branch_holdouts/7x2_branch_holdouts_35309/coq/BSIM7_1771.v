(* BSIM7_1771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=771649024 ops=5324306 p=12 *)
Lemma bsim_1771_00 : ~ halts (TM_from_str "1RB0RF_1RC1LB_1LB1RD_1LE0RC_1RF0LE_1RA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 5324322). vm_cast_no_check (eq_refl (Some false)). Qed.
