(* BSIM7_12147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110098905808 ops=28384445 p=12 *)
Lemma bsim_12147_00 : halts (TM_from_str "1RB1LB_1RC1RD_0LA1RG_0RA1LE_---0LF_1LD0LB_1RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28384461). vm_cast_no_check (eq_refl (Some true)). Qed.
