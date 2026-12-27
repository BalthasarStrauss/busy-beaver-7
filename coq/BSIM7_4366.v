(* BSIM7_4366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281474926379524 ops=34619640 p=12 *)
Lemma bsim_4366_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0RB_1LA0LA_1RF1RF_0RB0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34619656). vm_cast_no_check (eq_refl (Some true)). Qed.
