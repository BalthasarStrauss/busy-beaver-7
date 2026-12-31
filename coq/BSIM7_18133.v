(* BSIM7_18133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23340212478443 ops=20443990 p=12 *)
Lemma bsim_18133_00 : halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_1LE1RD_---1LC_1RC1RF_1LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20444006). vm_cast_no_check (eq_refl (Some true)). Qed.
