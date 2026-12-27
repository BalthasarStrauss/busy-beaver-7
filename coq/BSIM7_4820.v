(* BSIM7_4820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41163538245096 ops=29012825 p=7 *)
Lemma bsim_4820_00 : halts (TM_from_str "1RB1LD_0RC1LF_0LD1LC_0RE0LC_1RF---_1RG0RD_0LA0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29012841). vm_cast_no_check (eq_refl (Some true)). Qed.
