(* BSIM7_11655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178638251069255 ops=47250206 p=6 *)
Lemma bsim_11655_00 : halts (TM_from_str "1RB0LD_1LC0RC_1RD0LC_0LE1RF_1RD1LC_0RG---_1RA0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47250222). vm_cast_no_check (eq_refl (Some true)). Qed.
