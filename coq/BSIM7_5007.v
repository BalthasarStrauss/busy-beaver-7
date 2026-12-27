(* BSIM7_5007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11950008992271 ops=24988196 p=9 *)
Lemma bsim_5007_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LB1LD_0RA1LG_1RE1RF_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24988212). vm_cast_no_check (eq_refl (Some true)). Qed.
