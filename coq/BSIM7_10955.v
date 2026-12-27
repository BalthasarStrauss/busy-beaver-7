(* BSIM7_10955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203144091658537 ops=46323020 p=12 *)
Lemma bsim_10955_00 : halts (TM_from_str "1RB1RF_0RC1RG_0RD1RF_1LE0RB_0LA1LD_1LB0RF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46323036). vm_cast_no_check (eq_refl (Some true)). Qed.
