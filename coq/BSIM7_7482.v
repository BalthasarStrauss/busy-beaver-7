(* BSIM7_7482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184455976897 ops=23028129 p=10 *)
Lemma bsim_7482_00 : halts (TM_from_str "1RB0RC_1LC1RF_0LD1LD_0LE1LG_1LA1LE_1RG1RB_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23028145). vm_cast_no_check (eq_refl (Some true)). Qed.
