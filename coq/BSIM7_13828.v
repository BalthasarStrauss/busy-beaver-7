(* BSIM7_13828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66216459235 ops=22379501 p=12 *)
Lemma bsim_13828_00 : halts (TM_from_str "1RB1RE_0LC1RA_1RG1LD_0LE1RF_0RA0LC_---1LG_1LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
