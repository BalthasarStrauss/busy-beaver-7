(* BSIM7_498.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55962679325 ops=20015683 p=12 *)
Lemma bsim_498_00 : halts (TM_from_str "1RB1RA_0RC0LA_1LD1RF_1LE0LC_1RA1LD_0RG---_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20015699). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68100664661 ops=20204664 p=12 *)
Lemma bsim_498_01 : halts (TM_from_str "1RB1RE_0LC1LD_1LD1LB_1LE1LG_1RF0RA_---1RA_0RG1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20204680). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35924210519 ops=20310183 p=12 *)
Lemma bsim_498_02 : halts (TM_from_str "1RB1LE_1RC1LF_1LD1RD_0RG1LE_0LA0LB_1RC1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20310199). vm_cast_no_check (eq_refl (Some true)). Qed.
