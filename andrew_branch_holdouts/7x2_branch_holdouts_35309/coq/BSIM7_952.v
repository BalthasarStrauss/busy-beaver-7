(* BSIM7_952.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19886263189 ops=1673333 p=6 *)
Lemma bsim_952_00 : halts (TM_from_str "1RB1LG_1LC1RE_1LD0LB_1LA1LB_1LE0RF_0RD1RB_0LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1673349). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=244995337995 ops=1674871 p=12 *)
Lemma bsim_952_01 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1674887). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=149021150618 ops=1682333 p=12 *)
Lemma bsim_952_02 : halts (TM_from_str "1RB1LC_1RC---_1RD1LC_1LE1LD_0RF0LD_0RA0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1682349). vm_cast_no_check (eq_refl (Some true)). Qed.
