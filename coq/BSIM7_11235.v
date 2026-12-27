(* BSIM7_11235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144565160303 ops=46642570 p=12 *)
Lemma bsim_11235_00 : halts (TM_from_str "1RB1LA_1LC0RF_---1RD_1RF0LE_0LG1LD_1RA0RE_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46642586). vm_cast_no_check (eq_refl (Some true)). Qed.
