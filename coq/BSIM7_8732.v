(* BSIM7_8732.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821398375072 ops=40496479 p=8 *)
Lemma bsim_8732_00 : halts (TM_from_str "1RB1LE_0RC1RA_1RD0LA_1LB1RG_1RF1LE_---1LC_1RE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
