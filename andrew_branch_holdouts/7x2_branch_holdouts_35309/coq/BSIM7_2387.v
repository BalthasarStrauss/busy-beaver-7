(* BSIM7_2387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8989646017494 ops=15143178 p=12 *)
Lemma bsim_2387_00 : halts (TM_from_str "1RB1RF_0RC0LG_1RD0RB_1LE1LD_1RA0LD_1RA0RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 15143194). vm_cast_no_check (eq_refl (Some true)). Qed.
