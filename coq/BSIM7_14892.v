(* BSIM7_14892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63358567386707 ops=25849146 p=12 *)
Lemma bsim_14892_00 : halts (TM_from_str "1RB0LC_1LC1RE_1RE1LD_0LC1RA_0RF0RG_1LD0RA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25849162). vm_cast_no_check (eq_refl (Some true)). Qed.
