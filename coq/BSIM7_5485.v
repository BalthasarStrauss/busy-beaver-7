(* BSIM7_5485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77079968644103 ops=34835458 p=12 *)
Lemma bsim_5485_00 : halts (TM_from_str "1RB1RB_1LC0RE_0RD0LC_1LB1RD_0RF0LE_1RG---_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34835474). vm_cast_no_check (eq_refl (Some true)). Qed.
