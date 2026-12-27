(* BSIM7_10819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109250390567888 ops=45428758 p=12 *)
Lemma bsim_10819_00 : halts (TM_from_str "1RB1LE_0RC0RA_1RD0RA_1LA1LF_0LD0LA_1RE0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45428774). vm_cast_no_check (eq_refl (Some true)). Qed.
