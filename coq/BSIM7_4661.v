(* BSIM7_4661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15481468252626 ops=24609649 p=8 *)
Lemma bsim_4661_00 : halts (TM_from_str "1RB1LB_0LC0LE_---1RD_1LE0RG_0LA1LF_1LG0LA_1RD1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24609665). vm_cast_no_check (eq_refl (Some true)). Qed.
