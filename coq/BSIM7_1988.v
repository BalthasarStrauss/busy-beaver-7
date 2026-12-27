(* BSIM7_1988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163322641087 ops=28711794 p=12 *)
Lemma bsim_1988_00 : halts (TM_from_str "1RB1LD_1LC0RF_1RD0RA_0LE1RG_1LA1LC_1RC---_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28711810). vm_cast_no_check (eq_refl (Some true)). Qed.
