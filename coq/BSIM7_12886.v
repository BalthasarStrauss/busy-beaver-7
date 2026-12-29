(* BSIM7_12886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=204298857266586 ops=35259138 p=12 *)
Lemma bsim_12886_00 : ~ halts (TM_from_str "1RB0LD_1RC0LG_1RD0RF_1LE1RB_1LB1LA_0RE1RD_---0LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 35259154). vm_cast_no_check (eq_refl (Some false)). Qed.
