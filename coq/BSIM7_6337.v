(* BSIM7_6337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61123267266866 ops=32433212 p=12 *)
Lemma bsim_6337_00 : halts (TM_from_str "1RB0LA_1RC0RG_0RD1RF_0LE0RB_1LA0RB_1RE1LA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32433228). vm_cast_no_check (eq_refl (Some true)). Qed.
