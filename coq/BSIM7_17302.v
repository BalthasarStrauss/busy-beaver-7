(* BSIM7_17302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17722976925852 ops=24316093 p=12 *)
Lemma bsim_17302_00 : halts (TM_from_str "1RB---_0RC0RF_1LD0RG_1LE1RE_0LF0LE_0RA0LD_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24316109). vm_cast_no_check (eq_refl (Some true)). Qed.
