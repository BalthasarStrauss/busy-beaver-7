(* BSIM7_17785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178950283054 ops=20062451 p=12 *)
Lemma bsim_17785_00 : halts (TM_from_str "1RB1RG_1LC---_1LE0LD_0RB0RE_1RF0LC_1RG0RE_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20062467). vm_cast_no_check (eq_refl (Some true)). Qed.
