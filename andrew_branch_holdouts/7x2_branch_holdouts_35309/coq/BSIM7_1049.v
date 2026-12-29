(* BSIM7_1049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148645642177 ops=2166838 p=12 *)
Lemma bsim_1049_00 : halts (TM_from_str "1RB0LF_1LC1RG_1LD0LC_0RE0LC_---1RF_1RG0LD_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2166854). vm_cast_no_check (eq_refl (Some true)). Qed.
