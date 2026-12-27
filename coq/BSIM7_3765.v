(* BSIM7_3765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557980073197 ops=34113024 p=7 *)
Lemma bsim_3765_00 : halts (TM_from_str "1RB0RC_0LA1RG_1RD1LB_1LC0RE_0RB1RF_1RD---_0LE0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
