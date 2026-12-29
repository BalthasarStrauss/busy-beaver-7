(* BSIM7_6762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14943428695 ops=197492720 p=11 *)
Lemma bsim_6762_00 : halts (TM_from_str "1RB0RF_1RC0RG_1RD1LF_1LE0LF_---0RC_1LG1RA_0LA0RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 197492736). vm_cast_no_check (eq_refl (Some true)). Qed.
