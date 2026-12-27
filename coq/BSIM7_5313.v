(* BSIM7_5313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19154025512515 ops=34037722 p=12 *)
Lemma bsim_5313_00 : halts (TM_from_str "1RB1RF_1LC0RD_0RA1RD_1LB1LE_1LD0LD_1RG1RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34037738). vm_cast_no_check (eq_refl (Some true)). Qed.
