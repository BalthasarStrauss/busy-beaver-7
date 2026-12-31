(* BSIM7_17735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17512080611 ops=23576957 p=10 *)
Lemma bsim_17735_00 : halts (TM_from_str "1RB1LA_1RC0LB_1RD1RF_1RE0LF_1LA0LD_0RC0LG_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23576973). vm_cast_no_check (eq_refl (Some true)). Qed.
