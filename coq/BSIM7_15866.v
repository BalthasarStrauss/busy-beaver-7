(* BSIM7_15866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368853245725 ops=22730682 p=10 *)
Lemma bsim_15866_00 : halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA1RF_1LA0LA_1LF1RB_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
