(* BSIM7_6672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108128346418 ops=22185031 p=12 *)
Lemma bsim_6672_00 : halts (TM_from_str "1RB0RC_0LA1RF_1LD0RB_0LE0LC_1LA0LC_0RG---_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22185047). vm_cast_no_check (eq_refl (Some true)). Qed.
