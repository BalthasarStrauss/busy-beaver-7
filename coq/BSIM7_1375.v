(* BSIM7_1375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913829246940 ops=23060588 p=12 *)
Lemma bsim_1375_00 : halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_1LE1LG_0RB1RE_---0LB_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060604). vm_cast_no_check (eq_refl (Some true)). Qed.
