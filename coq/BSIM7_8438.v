(* BSIM7_8438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91150628484 ops=39756242 p=12 *)
Lemma bsim_8438_00 : halts (TM_from_str "1RB1RF_1LC0RE_1RD1LC_1RA0RE_---1RF_0LF0RG_1LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39756258). vm_cast_no_check (eq_refl (Some true)). Qed.
