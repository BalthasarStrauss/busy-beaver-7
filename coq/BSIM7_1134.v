(* BSIM7_1134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16771496811961 ops=21653429 p=10 *)
Lemma bsim_1134_00 : halts (TM_from_str "1RB0RE_1LC1RG_0RD0LC_1LE1RF_1LB0RA_---1RE_0RD1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21653445). vm_cast_no_check (eq_refl (Some true)). Qed.
