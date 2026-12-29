(* BSIM7_13428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209671719186280 ops=36317606 p=12 *)
Lemma bsim_13428_00 : halts (TM_from_str "1RB0LF_1LC0RC_---1LD_1RE0LD_1RB1RF_0RG0LE_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36317622). vm_cast_no_check (eq_refl (Some true)). Qed.
