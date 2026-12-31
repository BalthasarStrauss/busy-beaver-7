(* BSIM7_18533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28634868689 ops=21451699 p=12 *)
Lemma bsim_18533_00 : halts (TM_from_str "1RB1RE_1LC1RB_0RA1LD_0LB0LC_1LE0RF_1RG1RA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21451715). vm_cast_no_check (eq_refl (Some true)). Qed.
