(* BSIM7_4094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89392025469579 ops=30718258 p=12 *)
Lemma bsim_4094_00 : halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1LE0LD_0RB0LC_1LA0RG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718274). vm_cast_no_check (eq_refl (Some true)). Qed.
