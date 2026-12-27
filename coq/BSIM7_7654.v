(* BSIM7_7654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301656488902 ops=27083432 p=12 *)
Lemma bsim_7654_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RF_1LE1RG_1RB0LD_1RA1LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
