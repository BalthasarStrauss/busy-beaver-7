(* BSIM7_2216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43525675560583 ops=31240368 p=10 *)
Lemma bsim_2216_00 : halts (TM_from_str "1RB0LD_0LC1RC_0RE1RD_1LA0LD_1RG0RF_1RC---_1RA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31240384). vm_cast_no_check (eq_refl (Some true)). Qed.
