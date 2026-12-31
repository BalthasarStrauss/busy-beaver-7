(* BSIM7_17829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79626331764 ops=24569307 p=12 *)
Lemma bsim_17829_00 : halts (TM_from_str "1RB0LC_1RC0LG_1LD1LA_1RF1LE_0RB1LD_---0RD_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24569323). vm_cast_no_check (eq_refl (Some true)). Qed.
