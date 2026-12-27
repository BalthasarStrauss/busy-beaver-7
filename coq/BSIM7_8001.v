(* BSIM7_8001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17481974348666 ops=22258995 p=7 *)
Lemma bsim_8001_00 : halts (TM_from_str "1RB1LD_1RC---_1LA0RF_0LA1RE_1RC0LA_0RE1RG_0RD1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22259011). vm_cast_no_check (eq_refl (Some true)). Qed.
