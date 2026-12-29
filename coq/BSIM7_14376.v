(* BSIM7_14376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29544371251 ops=24949153 p=6 *)
Lemma bsim_14376_00 : halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0RF_1RF1RA_1RD1LG_0LB0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24949169). vm_cast_no_check (eq_refl (Some true)). Qed.
