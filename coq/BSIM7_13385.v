(* BSIM7_13385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63851464007021 ops=30718258 p=12 *)
Lemma bsim_13385_00 : halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_1LE0RE_1RE0RF_1RB1LE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718274). vm_cast_no_check (eq_refl (Some true)). Qed.
