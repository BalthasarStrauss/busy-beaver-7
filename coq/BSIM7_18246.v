(* BSIM7_18246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39220160454 ops=22293688 p=12 *)
Lemma bsim_18246_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_0LA1LD_0RG0LA_1RF0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293704). vm_cast_no_check (eq_refl (Some true)). Qed.
