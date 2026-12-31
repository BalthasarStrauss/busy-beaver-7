(* BSIM7_17620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217327548826 ops=20462777 p=12 *)
Lemma bsim_17620_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LC_0RG0RA_0RE0RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.
