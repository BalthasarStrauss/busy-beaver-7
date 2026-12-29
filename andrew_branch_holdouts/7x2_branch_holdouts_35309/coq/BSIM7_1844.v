(* BSIM7_1844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1948740268258 ops=6243628 p=12 *)
Lemma bsim_1844_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_1RF0LG_0LA1LF_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6243644). vm_cast_no_check (eq_refl (Some true)). Qed.
