(* BSIM7_15102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54201578051 ops=26169007 p=12 *)
Lemma bsim_15102_00 : halts (TM_from_str "1RB1LA_1LC1RD_1LA1LC_0RA0LE_0RF1LD_1RG1LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26169023). vm_cast_no_check (eq_refl (Some true)). Qed.
