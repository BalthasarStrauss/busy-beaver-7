(* BSIM7_7158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47019111051913 ops=29575849 p=12 *)
Lemma bsim_7158_00 : halts (TM_from_str "1RB0LD_1RC1RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29575865). vm_cast_no_check (eq_refl (Some true)). Qed.
