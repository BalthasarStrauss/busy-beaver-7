(* BSIM7_7914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10371209666145121 ops=892611432 p=9 *)
Lemma bsim_7914_00 : halts (TM_from_str "1RB0RF_1LC0RG_0LE1LD_1LC0LD_1LF1LG_1RA0RF_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 892611448). vm_cast_no_check (eq_refl (Some true)). Qed.
