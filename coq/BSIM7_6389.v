(* BSIM7_6389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17481977635896 ops=22258995 p=7 *)
Lemma bsim_6389_00 : halts (TM_from_str "1RB1LD_1RC0LA_1LA0RE_0LA1RB_0RB1RF_0RD0RG_0LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22259011). vm_cast_no_check (eq_refl (Some true)). Qed.
