(* BSIM7_10914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=98449015415 ops=45994274 p=6 *)
Lemma bsim_10914_00 : ~ halts (TM_from_str "1RB1LC_0LC---_1LE1LD_0RA0LE_1RF0LC_1RA0RG_0RF1RE") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 45994290). vm_cast_no_check (eq_refl (Some false)). Qed.
