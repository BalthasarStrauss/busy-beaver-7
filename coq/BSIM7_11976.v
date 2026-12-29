(* BSIM7_11976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47890051839339 ops=25787354 p=12 *)
Lemma bsim_11976_00 : halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RD0RE_0LF1RA_1LB1RD_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25787370). vm_cast_no_check (eq_refl (Some true)). Qed.
