(* BSIM7_10882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168723470081788 ops=45872042 p=7 *)
Lemma bsim_10882_00 : halts (TM_from_str "1RB0RG_0LC1RE_1LC0LD_1RE1LF_0RF---_1RG0LF_1RA0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 45872058). vm_cast_no_check (eq_refl (Some true)). Qed.
