(* BSIM7_1309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15231893829685 ops=21953476 p=12 *)
Lemma bsim_1309_00 : halts (TM_from_str "1RB---_1LC1RE_1RA0LD_0LC1LD_1RF0RC_1RB0RG_0RF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21953492). vm_cast_no_check (eq_refl (Some true)). Qed.
