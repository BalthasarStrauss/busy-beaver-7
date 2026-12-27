(* BSIM7_8425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103527054602072 ops=39716541 p=7 *)
Lemma bsim_8425_00 : halts (TM_from_str "1RB0RB_1LC1RF_1RF0RD_---1RE_0RC0LG_1LG0RA_0LE1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39716557). vm_cast_no_check (eq_refl (Some true)). Qed.
