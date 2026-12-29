(* BSIM7_6185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=417000369394766 ops=96002164 p=12 *)
Lemma bsim_6185_00 : halts (TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE0LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96002180). vm_cast_no_check (eq_refl (Some true)). Qed.
