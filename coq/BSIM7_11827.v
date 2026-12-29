(* BSIM7_11827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84926648289 ops=27866616 p=8 *)
Lemma bsim_11827_00 : halts (TM_from_str "1RB0LD_0LC0RG_1LA1LD_1RE1LC_1RF0RD_1LA1LG_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27866632). vm_cast_no_check (eq_refl (Some true)). Qed.
