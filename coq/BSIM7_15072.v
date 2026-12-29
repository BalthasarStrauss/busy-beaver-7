(* BSIM7_15072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115758548731679 ops=25883810 p=12 *)
Lemma bsim_15072_00 : halts (TM_from_str "1RB0RF_1RC0RA_0LD0RE_1LE1LD_0LF1RG_1RD0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25883826). vm_cast_no_check (eq_refl (Some true)). Qed.
