(* BSIM7_9493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215966163066 ops=42577464 p=12 *)
Lemma bsim_9493_00 : halts (TM_from_str "1RB1RF_1RC0LD_1LD1LE_1LF1LC_0RB0RG_1RG0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42577480). vm_cast_no_check (eq_refl (Some true)). Qed.
