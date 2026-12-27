(* BSIM7_8261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96958266680260 ops=38676616 p=12 *)
Lemma bsim_8261_00 : halts (TM_from_str "1RB0RC_1RC1RG_1LD0RF_1LE1RA_1RB0LC_0RD1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38676632). vm_cast_no_check (eq_refl (Some true)). Qed.
