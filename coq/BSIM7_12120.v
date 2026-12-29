(* BSIM7_12120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115037074051440 ops=24649741 p=12 *)
Lemma bsim_12120_00 : halts (TM_from_str "1RB1RA_1LC1RE_0LE0LD_1LA0LD_0RB0RF_1RA1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24649757). vm_cast_no_check (eq_refl (Some true)). Qed.
