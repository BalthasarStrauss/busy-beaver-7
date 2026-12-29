(* BSIM7_13060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7995669000556 ops=32888090 p=12 *)
Lemma bsim_13060_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LA1LD_1RE0LG_1RB0RB_1LD0RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32888106). vm_cast_no_check (eq_refl (Some true)). Qed.
