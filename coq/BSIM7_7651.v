(* BSIM7_7651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28589079462188 ops=27005648 p=12 *)
Lemma bsim_7651_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0LE0LB_1RE1RF_1LC1LG_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27005664). vm_cast_no_check (eq_refl (Some true)). Qed.
