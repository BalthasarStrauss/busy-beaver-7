(* BSIM7_7534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=283842065962280 ops=384157927 p=8 *)
Lemma bsim_7534_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1RF_0LC0RG_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 384157943). vm_cast_no_check (eq_refl (Some true)). Qed.
