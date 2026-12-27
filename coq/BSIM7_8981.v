(* BSIM7_8981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=432132966415 ops=41295191 p=12 *)
Lemma bsim_8981_00 : halts (TM_from_str "1RB1LG_1RC1RD_1LD0LB_1LA0LE_---1LF_1LC0RA_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41295207). vm_cast_no_check (eq_refl (Some true)). Qed.
