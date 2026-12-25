(* BSIM7_1232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101032481680 ops=21315365 p=12 *)
Lemma bsim_1232_00 : halts (TM_from_str "1RB0RD_1RC1RG_0LD0RF_0RE1LD_---0LF_1RA1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21315381). vm_cast_no_check (eq_refl (Some true)). Qed.
