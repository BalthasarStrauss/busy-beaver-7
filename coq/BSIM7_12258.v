(* BSIM7_12258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131194157594 ops=22070082 p=12 *)
Lemma bsim_12258_00 : halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0LC1RG_1RA1RF_0RD1LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22070098). vm_cast_no_check (eq_refl (Some true)). Qed.
