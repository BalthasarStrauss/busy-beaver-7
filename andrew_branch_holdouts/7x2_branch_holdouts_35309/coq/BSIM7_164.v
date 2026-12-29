(* BSIM7_164.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14131276229 ops=479009 p=10 *)
Lemma bsim_164_00 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE1LG_1LA0RE_1LB0RE_1RA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479025). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14130931961 ops=479009 p=10 *)
Lemma bsim_164_01 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE1LG_1LA0RE_1LB0RE_1RB0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479025). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14130931961 ops=479009 p=10 *)
Lemma bsim_164_02 : halts (TM_from_str "1RB0RB_1LC0RG_---0LD_1LE1LA_1LF0RE_1RB0LE_1LB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479025). vm_cast_no_check (eq_refl (Some true)). Qed.
