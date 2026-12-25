(* BSIM7_1044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=443737099639 ops=86333648 p=12 *)
Lemma bsim_1044_00 : halts (TM_from_str "1RB0LD_1LC0RF_1LA0RA_1RE1LC_1LE1LC_---0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333664). vm_cast_no_check (eq_refl (Some true)). Qed.
