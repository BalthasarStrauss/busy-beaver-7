(* BSIM7_10842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4416146187319 ops=45560359 p=8 *)
Lemma bsim_10842_00 : halts (TM_from_str "1RB1RE_1RC0RG_1LD0RB_1LE0LD_1RF0LC_---0RA_1LD1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45560375). vm_cast_no_check (eq_refl (Some true)). Qed.
