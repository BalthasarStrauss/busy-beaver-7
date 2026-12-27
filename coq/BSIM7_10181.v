(* BSIM7_10181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165241202064854 ops=39006781 p=10 *)
Lemma bsim_10181_00 : halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1RE0RA_1LF0RF_1RA1LG_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39006797). vm_cast_no_check (eq_refl (Some true)). Qed.
