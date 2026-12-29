(* BSIM7_111.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12470684041 ops=479866 p=12 *)
Lemma bsim_111_00 : halts (TM_from_str "1RB0LD_0RC1LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684039 ops=479866 p=12 *)
Lemma bsim_111_01 : halts (TM_from_str "1RB0LD_0RC1LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=12470684030 ops=479866 p=12 *)
Lemma bsim_111_02 : ~ halts (TM_from_str "1RB0LD_0RC1LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some false)). Qed.
