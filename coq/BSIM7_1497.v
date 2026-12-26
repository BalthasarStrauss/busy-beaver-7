(* BSIM7_1497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648608519831 ops=24253261 p=12 *)
Lemma bsim_1497_00 : halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_0LD0LE_1LA1LG_0LE---_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24253277). vm_cast_no_check (eq_refl (Some true)). Qed.
