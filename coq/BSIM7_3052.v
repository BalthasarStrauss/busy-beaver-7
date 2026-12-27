(* BSIM7_3052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146328238559277 ops=35859896 p=12 *)
Lemma bsim_3052_00 : halts (TM_from_str "1RB1RE_0RC0LD_1LC1RD_1RE1LD_1RF0LE_0RA0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35859912). vm_cast_no_check (eq_refl (Some true)). Qed.
