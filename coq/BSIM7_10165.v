(* BSIM7_10165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9002937596957 ops=35682478 p=12 *)
Lemma bsim_10165_00 : halts (TM_from_str "1RB0RE_1LB0RC_1RA0LD_1LE0RF_0LC0LD_1RD1RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35682494). vm_cast_no_check (eq_refl (Some true)). Qed.
