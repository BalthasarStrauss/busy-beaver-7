(* BSIM7_6680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21626285333734 ops=22808828 p=10 *)
Lemma bsim_6680_00 : halts (TM_from_str "1RB---_0LC1RF_0LF1LD_0LE1RF_0RA0RB_1LG0RD_1LA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22808844). vm_cast_no_check (eq_refl (Some true)). Qed.
