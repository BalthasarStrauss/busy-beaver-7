(* BSIM7_227.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51539644597 ops=59248371 p=12 *)
Lemma bsim_227_00 : halts (TM_from_str "1RB1RA_1LC0RC_1LC1LD_0RA1LE_---0LF_0LG0RF_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59248387). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101720360726 ops=89394358 p=6 *)
Lemma bsim_227_01 : halts (TM_from_str "1RB0RG_0RC0LD_0LD0RC_1LE0RD_1RA0LF_0LB1LF_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 89394374). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=222843203381891 ops=90484143 p=12 *)
Lemma bsim_227_02 : halts (TM_from_str "1RB0LB_1LB0RC_1RA0LD_1LC0LE_1LF0RC_1RE0LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90484159). vm_cast_no_check (eq_refl (Some true)). Qed.
