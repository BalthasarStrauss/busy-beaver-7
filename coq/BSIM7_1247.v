(* BSIM7_1247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21897221442416 ops=22445238 p=12 *)
Lemma bsim_1247_00 : halts (TM_from_str "1RB1RA_1LC1RF_0LD1LC_1LE0LD_0RA0LB_0RG0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22445254). vm_cast_no_check (eq_refl (Some true)). Qed.
