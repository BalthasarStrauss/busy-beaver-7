(* BSIM7_10083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913838756732 ops=23060588 p=12 *)
Lemma bsim_10083_00 : halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_1LD1RE_0RA1RF_0RB1LD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060604). vm_cast_no_check (eq_refl (Some true)). Qed.
