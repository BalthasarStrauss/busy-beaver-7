(* BSIM7_1040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=859808472 ops=2143496 p=12 *)
Lemma bsim_1040_00 : ~ halts (TM_from_str "1RB0LG_1RC1RA_1LD1RE_1LB1LD_---1RF_0LE0RB_0RA1LG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 2143512). vm_cast_no_check (eq_refl (Some false)). Qed.
