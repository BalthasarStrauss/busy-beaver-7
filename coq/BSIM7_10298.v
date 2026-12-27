(* BSIM7_10298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163487588197 ops=43953919 p=12 *)
Lemma bsim_10298_00 : halts (TM_from_str "1RB1LG_0RC0RF_1LD1RG_0LE0LD_0RA0LC_1RE0LD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43953935). vm_cast_no_check (eq_refl (Some true)). Qed.
