(* BSIM7_15448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24210907157 ops=26558648 p=8 *)
Lemma bsim_15448_00 : halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_1LE0LE_1RC1RF_0LD1LA_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26558664). vm_cast_no_check (eq_refl (Some true)). Qed.
