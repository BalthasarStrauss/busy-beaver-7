(* BSIM7_3238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36891381033205 ops=28132226 p=10 *)
Lemma bsim_3238_00 : halts (TM_from_str "1RB0RD_0LC0RF_1LF1LD_1RA1LE_0LD1LC_0LG0RA_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28132242). vm_cast_no_check (eq_refl (Some true)). Qed.
