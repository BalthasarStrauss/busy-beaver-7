(* BSIM7_13117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17659106940020 ops=21307008 p=12 *)
Lemma bsim_13117_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD1LG_0RB0LE_1RD1LF_0LC1LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21307024). vm_cast_no_check (eq_refl (Some true)). Qed.
