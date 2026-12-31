(* BSIM7_16851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38088928834428 ops=23161078 p=12 *)
Lemma bsim_16851_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD---_1RE1RD_1LA0LE_1RG1LA_0RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23161094). vm_cast_no_check (eq_refl (Some true)). Qed.
