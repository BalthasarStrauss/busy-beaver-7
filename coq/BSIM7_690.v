(* BSIM7_690.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=259708703651 ops=28507884 p=12 *)
Lemma bsim_690_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LA1RG_1LC0LE_1LF1LD_1RA1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28507900). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5573614807290 ops=28608651 p=12 *)
Lemma bsim_690_01 : halts (TM_from_str "1RB0RG_1RC0RA_0RD1RD_1LE1RA_0LF0LE_1LC1LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28608667). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=314693300504 ops=28681373 p=8 *)
Lemma bsim_690_02 : halts (TM_from_str "1RB1RG_1RC0RB_1LD1RA_0LE0LD_1RE1LF_0RC0RE_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28681389). vm_cast_no_check (eq_refl (Some true)). Qed.
