(* BSIM7_10792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110743811534 ops=45278953 p=12 *)
Lemma bsim_10792_00 : halts (TM_from_str "1RB0LE_1LC1RF_1LE0RD_1RE1RC_1LA1LC_0RG1RB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45278969). vm_cast_no_check (eq_refl (Some true)). Qed.
