(* BSIM7_7414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27435201648 ops=311610442 p=12 *)
Lemma bsim_7414_00 : halts (TM_from_str "1RB0LE_0RC1RG_1RD0LA_1RE1RA_1LC1RF_1RE0RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311610458). vm_cast_no_check (eq_refl (Some true)). Qed.
