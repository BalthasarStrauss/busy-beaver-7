(* BSIM7_3863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117671395709927 ops=35119170 p=12 *)
Lemma bsim_3863_00 : halts (TM_from_str "1RB1RD_1LC1LE_1RF0LD_1LA0LF_---1LC_0LG0RF_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35119186). vm_cast_no_check (eq_refl (Some true)). Qed.
