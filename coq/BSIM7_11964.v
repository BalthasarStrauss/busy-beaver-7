(* BSIM7_11964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8772877462700 ops=24538787 p=9 *)
Lemma bsim_11964_00 : halts (TM_from_str "1RB1LC_0RC0LE_0RD0RF_1LE0RB_1LD0LA_---0RG_1LC1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24538803). vm_cast_no_check (eq_refl (Some true)). Qed.
