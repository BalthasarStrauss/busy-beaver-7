(* BSIM7_4992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913829246928 ops=23060588 p=12 *)
Lemma bsim_4992_00 : halts (TM_from_str "1RB1RF_1LC1RD_1LA0LC_1LE1RG_0RB1RE_---0LG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060604). vm_cast_no_check (eq_refl (Some true)). Qed.
