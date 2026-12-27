(* BSIM7_4382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50020239579893 ops=35721377 p=12 *)
Lemma bsim_4382_00 : halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1RE---_1LF1LE_1RA0LE_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35721393). vm_cast_no_check (eq_refl (Some true)). Qed.
