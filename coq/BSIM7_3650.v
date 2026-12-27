(* BSIM7_3650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3959879131981 ops=20282831 p=12 *)
Lemma bsim_3650_00 : halts (TM_from_str "1RB0RF_1LC0LB_1RD1LB_0RA1RE_1RC0RD_---1RG_1RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20282847). vm_cast_no_check (eq_refl (Some true)). Qed.
