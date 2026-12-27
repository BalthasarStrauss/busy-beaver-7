(* BSIM7_10835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210332150662076 ops=45531221 p=12 *)
Lemma bsim_10835_00 : halts (TM_from_str "1RB1RG_1RC1RA_0LD1LC_1RE1LD_1RF0LE_0RG---_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45531237). vm_cast_no_check (eq_refl (Some true)). Qed.
