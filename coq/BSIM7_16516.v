(* BSIM7_16516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13843299095528 ops=22135641 p=9 *)
Lemma bsim_16516_00 : halts (TM_from_str "1RB0RA_1RC0LC_1LD1RE_1LB0LD_1RF0RD_0LA1RG_0LC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
