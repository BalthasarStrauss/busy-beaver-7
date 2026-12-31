(* BSIM7_17080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61092194386843 ops=22950087 p=12 *)
Lemma bsim_17080_00 : halts (TM_from_str "1RB1RG_0RC0RE_1RD1LA_0LC1RF_1LE1LC_1RA0RB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22950103). vm_cast_no_check (eq_refl (Some true)). Qed.
