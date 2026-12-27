(* BSIM7_6594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157334191389 ops=34535219 p=12 *)
Lemma bsim_6594_00 : halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_0LA0RE_1RD1RF_0LG1RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34535235). vm_cast_no_check (eq_refl (Some true)). Qed.
