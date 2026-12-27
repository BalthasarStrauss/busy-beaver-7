(* BSIM7_10776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65096851085639 ops=45224116 p=12 *)
Lemma bsim_10776_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_1LE0LD_0LF0LD_0RB1RB_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45224132). vm_cast_no_check (eq_refl (Some true)). Qed.
