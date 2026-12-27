(* BSIM7_7532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39017582578 ops=23753990 p=12 *)
Lemma bsim_7532_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RD1LB_---1RE_1RD1RF_0LB1RG_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23754006). vm_cast_no_check (eq_refl (Some true)). Qed.
