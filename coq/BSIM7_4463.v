(* BSIM7_4463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27441773647471 ops=29850333 p=12 *)
Lemma bsim_4463_00 : halts (TM_from_str "1RB0RE_1RC1RB_0RD0RF_1LE1LD_1LA1LC_1RG0LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.
