(* BSIM7_548.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83221433495 ops=31438399 p=12 *)
Lemma bsim_548_00 : halts (TM_from_str "1RB1RC_1LA1RA_---0LD_1LA0LE_1RF1RG_1LC0LE_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62435427497 ops=31438399 p=12 *)
Lemma bsim_548_01 : halts (TM_from_str "1RB1RC_1LA1RA_---0LD_1LA0LE_1RF1RG_1LG0RE_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83221429497 ops=31438399 p=12 *)
Lemma bsim_548_02 : halts (TM_from_str "1RB1RG_0LC1RA_1LE0LD_1RC1RE_0RD0LF_1LA0LD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.
