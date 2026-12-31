(* BSIM7_15687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=330460298666014 ops=27106684 p=12 *)
Lemma bsim_15687_00 : halts (TM_from_str "1RB0LA_0RC---_1RD1LC_0LE0LA_1LC1RF_1RG0RF_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27106700). vm_cast_no_check (eq_refl (Some true)). Qed.
