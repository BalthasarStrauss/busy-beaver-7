(* BSIM7_15814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31535454930309 ops=27425226 p=12 *)
Lemma bsim_15814_00 : halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_0LE0LD_0RA0RF_0LC1RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27425242). vm_cast_no_check (eq_refl (Some true)). Qed.
