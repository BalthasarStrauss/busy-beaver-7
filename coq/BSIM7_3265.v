(* BSIM7_3265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71387328645381 ops=33457373 p=12 *)
Lemma bsim_3265_00 : halts (TM_from_str "1RB1RE_0RC0LC_1LD0RF_1LE0LD_1RA0RB_0LE1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33457389). vm_cast_no_check (eq_refl (Some true)). Qed.
