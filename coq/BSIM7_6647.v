(* BSIM7_6647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39256111825 ops=20605945 p=12 *)
Lemma bsim_6647_00 : halts (TM_from_str "1RB1LF_1RC1RF_1LD1LE_---0LC_0RA1RE_1LA0LG_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20605961). vm_cast_no_check (eq_refl (Some true)). Qed.
