(* BSIM7_15269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41915012827452 ops=26342453 p=12 *)
Lemma bsim_15269_00 : halts (TM_from_str "1RB0LD_1RC1RC_1LA1RF_0LA0RE_1LD---_0RG1RB_0RD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26342469). vm_cast_no_check (eq_refl (Some true)). Qed.
