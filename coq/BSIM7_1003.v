(* BSIM7_1003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20217009237619 ops=35923804 p=12 *)
Lemma bsim_1003_00 : halts (TM_from_str "1RB1RG_1RC1RA_0LD0RF_1LE1LD_0LA1LC_---1RG_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35923820). vm_cast_no_check (eq_refl (Some true)). Qed.
