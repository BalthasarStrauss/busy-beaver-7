(* BSIM7_13781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112851348793206 ops=20745092 p=8 *)
Lemma bsim_13781_00 : halts (TM_from_str "1RB1RE_1RC1RA_1LD0RF_0LE1LD_1RA0LC_1LF1RG_---0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20745108). vm_cast_no_check (eq_refl (Some true)). Qed.
