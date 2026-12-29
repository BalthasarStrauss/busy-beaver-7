(* BSIM7_968.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28180150993 ops=1890813 p=12 *)
Lemma bsim_968_00 : halts (TM_from_str "1RB0RB_1LC1RG_0RD0LB_1LE1RC_1RF---_1RE0RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1890829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=188263399693 ops=1890980 p=12 *)
Lemma bsim_968_01 : halts (TM_from_str "1RB1LC_1RC---_1RD0RE_1LE1LD_0RF0LD_0RA0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1890996). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=398916728981 ops=1891815 p=12 *)
Lemma bsim_968_02 : halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_0RE1RG_0LG0LB_1RE0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1891831). vm_cast_no_check (eq_refl (Some true)). Qed.
