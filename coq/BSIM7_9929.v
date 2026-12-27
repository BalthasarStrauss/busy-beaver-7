(* BSIM7_9929.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220934598937168 ops=43376025 p=12 *)
Lemma bsim_9929_00 : halts (TM_from_str "1RB1RC_1LC0RC_1RA0LD_1LE1LD_1RF0LB_1RG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43376041). vm_cast_no_check (eq_refl (Some true)). Qed.
