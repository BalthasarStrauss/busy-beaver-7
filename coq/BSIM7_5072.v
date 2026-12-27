(* BSIM7_5072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140162780167417 ops=20438611 p=12 *)
Lemma bsim_5072_00 : halts (TM_from_str "1RB0RA_1LC0LG_0LE1LD_0LB0LF_0LF1LF_1RF1LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20438627). vm_cast_no_check (eq_refl (Some true)). Qed.
