(* BSIM7_7636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20907890989 ops=445237450 p=12 *)
Lemma bsim_7636_00 : halts (TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RE_0LA1RF_0RG---_1RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 445237466). vm_cast_no_check (eq_refl (Some true)). Qed.
