(* BSIM7_4027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109247786799846 ops=40323133 p=12 *)
Lemma bsim_4027_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA0RA_0LG1RF_---0LD_1LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40323149). vm_cast_no_check (eq_refl (Some true)). Qed.
