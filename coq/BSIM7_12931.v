(* BSIM7_12931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163431361130 ops=41411843 p=12 *)
Lemma bsim_12931_00 : halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_1RE0LC_0RF1RE_1RA1LD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411859). vm_cast_no_check (eq_refl (Some true)). Qed.
