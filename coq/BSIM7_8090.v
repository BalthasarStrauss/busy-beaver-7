(* BSIM7_8090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36432958878737 ops=35097280 p=12 *)
Lemma bsim_8090_00 : halts (TM_from_str "1RB1LA_0RC1RF_1RD0LF_1RE0RA_1LF1RG_0RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35097296). vm_cast_no_check (eq_refl (Some true)). Qed.
