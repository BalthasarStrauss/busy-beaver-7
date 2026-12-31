(* BSIM7_16430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85279025567 ops=21815817 p=12 *)
Lemma bsim_16430_00 : halts (TM_from_str "1RB1LA_1LC1RE_0LA0LD_1LA0RF_1LD0RD_0RG0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815833). vm_cast_no_check (eq_refl (Some true)). Qed.
