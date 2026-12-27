(* BSIM7_10554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=3828955841470 ops=22125782 p=12 *)
Lemma bsim_10554_00 : ~ halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LE0LG_1LA0LD_1RF0RA_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 22125798). vm_cast_no_check (eq_refl (Some false)). Qed.
