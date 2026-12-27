(* BSIM7_4458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45041853129120 ops=28832114 p=12 *)
Lemma bsim_4458_00 : halts (TM_from_str "1RB0LC_1LC1RE_1RD1LC_1LD1LA_---1RF_0LG0RF_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28832130). vm_cast_no_check (eq_refl (Some true)). Qed.
