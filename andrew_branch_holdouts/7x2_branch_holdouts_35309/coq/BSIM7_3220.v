(* BSIM7_3220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118185449755426 ops=27765451 p=12 *)
Lemma bsim_3220_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_0RF1LC_0RD1LB_---1RA_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27765467). vm_cast_no_check (eq_refl (Some true)). Qed.
