(* BSIM7_18065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103967421325038 ops=21789850 p=12 *)
Lemma bsim_18065_00 : halts (TM_from_str "1RB0RB_1LC1RC_1LF0RD_0RG1LE_1RA1RF_---0LD_0LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21789866). vm_cast_no_check (eq_refl (Some true)). Qed.
