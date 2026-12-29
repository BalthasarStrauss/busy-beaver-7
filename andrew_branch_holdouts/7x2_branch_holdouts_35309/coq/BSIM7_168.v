(* BSIM7_168.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14131276227 ops=479010 p=10 *)
Lemma bsim_168_00 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE1LG_1LA0RE_1LB0RE_1RA1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14131276226 ops=479010 p=10 *)
Lemma bsim_168_01 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE1LG_1LA0RE_1LB0RE_1RA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14130931959 ops=479010 p=10 *)
Lemma bsim_168_02 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE1LG_1LA0RE_1LB0RE_1RB0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.
