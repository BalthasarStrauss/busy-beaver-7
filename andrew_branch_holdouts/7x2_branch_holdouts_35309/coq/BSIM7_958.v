(* BSIM7_958.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88335197738 ops=1722075 p=12 *)
Lemma bsim_958_00 : halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LE0LC_0LA0RF_0RG0RA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1722091). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88335197738 ops=1722075 p=12 *)
Lemma bsim_958_01 : halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LE0LC_0LA0RF_0RG1LA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1722091). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88335197738 ops=1722075 p=12 *)
Lemma bsim_958_02 : halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LE0LC_0LA0RF_0RG1RA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1722091). vm_cast_no_check (eq_refl (Some true)). Qed.
