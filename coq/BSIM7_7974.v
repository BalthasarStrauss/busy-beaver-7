(* BSIM7_7974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10157380121316 ops=35226796 p=12 *)
Lemma bsim_7974_00 : halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LB---_1LF0LC_0LG1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35226812). vm_cast_no_check (eq_refl (Some true)). Qed.
