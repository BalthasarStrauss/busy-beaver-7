(* BSIM7_13034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47019107922093 ops=29888869 p=12 *)
Lemma bsim_13034_00 : halts (TM_from_str "1RB0LE_0LC1LB_1RD1LA_0RE0RD_1LF1RD_1LB1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29888885). vm_cast_no_check (eq_refl (Some true)). Qed.
