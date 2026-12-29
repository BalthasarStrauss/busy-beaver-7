(* BSIM7_14683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49702058804 ops=22379077 p=12 *)
Lemma bsim_14683_00 : halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RE0RB_0LB1RF_1RG0LD_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379093). vm_cast_no_check (eq_refl (Some true)). Qed.
