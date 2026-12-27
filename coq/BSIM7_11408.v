(* BSIM7_11408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106562194086883 ops=47253800 p=12 *)
Lemma bsim_11408_00 : halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LE1RG_1RA1LF_1LB1RB_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47253816). vm_cast_no_check (eq_refl (Some true)). Qed.
