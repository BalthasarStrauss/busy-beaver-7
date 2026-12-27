(* BSIM7_8943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39383457623813 ops=41141502 p=12 *)
Lemma bsim_8943_00 : halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1LE1LB_1RA0RG_0RA0RE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41141518). vm_cast_no_check (eq_refl (Some true)). Qed.
