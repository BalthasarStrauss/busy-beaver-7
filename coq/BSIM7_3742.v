(* BSIM7_3742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081272986008 ops=30283347 p=12 *)
Lemma bsim_3742_00 : halts (TM_from_str "1RB1LG_1LC0RE_1RA0LD_1LA1LF_0RF0RD_0LC1RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30283363). vm_cast_no_check (eq_refl (Some true)). Qed.
