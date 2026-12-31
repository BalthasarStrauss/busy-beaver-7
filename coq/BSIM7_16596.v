(* BSIM7_16596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82720310314 ops=22379077 p=12 *)
Lemma bsim_16596_00 : halts (TM_from_str "1RB1LB_1LA1LC_0LB1RD_1RE0LE_---0RF_1RG1LC_0RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
