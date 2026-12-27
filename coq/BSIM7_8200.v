(* BSIM7_8200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146290703661071 ops=38342625 p=12 *)
Lemma bsim_8200_00 : halts (TM_from_str "1RB1LE_1RC1LF_0RD0RE_1LE1RF_0LA0LE_1RB0RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38342641). vm_cast_no_check (eq_refl (Some true)). Qed.
