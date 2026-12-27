(* BSIM7_9129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66475084789 ops=28293071 p=8 *)
Lemma bsim_9129_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0RD_0RF0LE_1LD1RG_---1LC_1LC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28293087). vm_cast_no_check (eq_refl (Some true)). Qed.
