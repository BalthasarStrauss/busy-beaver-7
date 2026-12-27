(* BSIM7_10532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26544899427562 ops=20739261 p=12 *)
Lemma bsim_10532_00 : halts (TM_from_str "1RB0RE_1LC0LC_1LD1LC_0RE1LA_1RF1RA_1LF1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20739277). vm_cast_no_check (eq_refl (Some true)). Qed.
