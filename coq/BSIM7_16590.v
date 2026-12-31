(* BSIM7_16590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20405234369277 ops=22333624 p=12 *)
Lemma bsim_16590_00 : halts (TM_from_str "1RB0LD_1LC0LC_0LA0RA_1LE---_1RF1LB_1RG0RF_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22333640). vm_cast_no_check (eq_refl (Some true)). Qed.
