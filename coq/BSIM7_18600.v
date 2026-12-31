(* BSIM7_18600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125100422129711 ops=23789950 p=12 *)
Lemma bsim_18600_00 : halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_1LE0LG_1RA1LE_1RE0RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23789966). vm_cast_no_check (eq_refl (Some true)). Qed.
