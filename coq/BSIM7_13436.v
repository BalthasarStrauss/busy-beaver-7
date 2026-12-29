(* BSIM7_13436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179165035566948 ops=37212934 p=12 *)
Lemma bsim_13436_00 : halts (TM_from_str "1RB0LC_1RC1LA_1LD1RF_1LE0LD_1RA0LD_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37212950). vm_cast_no_check (eq_refl (Some true)). Qed.
