(* BSIM7_6016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26956034278037 ops=35073438 p=12 *)
Lemma bsim_6016_00 : halts (TM_from_str "1RB1LE_1RC0LA_1RD0RB_1LA0LC_---1LF_1LG1LB_1RG1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073454). vm_cast_no_check (eq_refl (Some true)). Qed.
