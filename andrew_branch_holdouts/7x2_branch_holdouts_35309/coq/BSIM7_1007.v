(* BSIM7_1007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=420270699345 ops=2020149 p=7 *)
Lemma bsim_1007_00 : halts (TM_from_str "1RB1LG_1LC1RD_---0LD_1LE0LD_0LF1LA_1RA0RF_1LB1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 2020165). vm_cast_no_check (eq_refl (Some true)). Qed.
