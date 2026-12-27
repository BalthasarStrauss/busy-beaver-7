(* BSIM7_5911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11740197259012 ops=20420572 p=12 *)
Lemma bsim_5911_00 : halts (TM_from_str "1RB0RE_1RC1RG_1LD1LC_1RE0LC_1RF1RA_---1RG_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20420588). vm_cast_no_check (eq_refl (Some true)). Qed.
