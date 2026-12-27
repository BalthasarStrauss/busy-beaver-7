(* BSIM7_8979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=333913991968375 ops=41290504 p=12 *)
Lemma bsim_8979_00 : halts (TM_from_str "1RB1LG_1LC1LF_---1LD_1LE1RG_1LA0LA_1RE0RA_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41290520). vm_cast_no_check (eq_refl (Some true)). Qed.
