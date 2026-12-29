(* BSIM7_107.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760584688 ops=463484 p=12 *)
Lemma bsim_107_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1RG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684039 ops=479866 p=12 *)
Lemma bsim_107_01 : halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684039 ops=479866 p=12 *)
Lemma bsim_107_02 : halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.
