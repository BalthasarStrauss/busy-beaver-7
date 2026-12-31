(* BSIM7_18290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53680586130080 ops=22414241 p=12 *)
Lemma bsim_18290_00 : halts (TM_from_str "1RB0RG_1RC1LD_1LD0RA_0RF0LE_1RE0LC_0LG1RD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22414257). vm_cast_no_check (eq_refl (Some true)). Qed.
