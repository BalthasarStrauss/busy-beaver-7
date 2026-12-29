(* BSIM7_2328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19234040569 ops=13962049 p=12 *)
Lemma bsim_2328_00 : halts (TM_from_str "1RB---_1RC0LG_1RD1RB_1LE0LA_1RG0RF_1RE1LD_1LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13962065). vm_cast_no_check (eq_refl (Some true)). Qed.
