(* BSIM7_11819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81744450156491 ops=26594642 p=12 *)
Lemma bsim_11819_00 : halts (TM_from_str "1RB1LC_1LB0RC_1RG1LD_1RE1LE_0LF0LD_1LA1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26594658). vm_cast_no_check (eq_refl (Some true)). Qed.
