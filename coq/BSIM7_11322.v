(* BSIM7_11322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=272409437578 ops=46826695 p=9 *)
Lemma bsim_11322_00 : halts (TM_from_str "1RB1RD_1RC0RG_1RD0RE_1LE1LC_1RF0LD_1RA1RA_1RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46826711). vm_cast_no_check (eq_refl (Some true)). Qed.
