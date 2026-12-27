(* BSIM7_7272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54104833569829 ops=27310906 p=12 *)
Lemma bsim_7272_00 : halts (TM_from_str "1RB0LC_0RC1RG_1LD1RB_1LE0LA_1LA0RF_---1LD_1RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27310922). vm_cast_no_check (eq_refl (Some true)). Qed.
