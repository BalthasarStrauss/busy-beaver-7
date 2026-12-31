(* BSIM7_18718.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50859793129 ops=24432168 p=12 *)
Lemma bsim_18718_00 : halts (TM_from_str "1RB1RF_1LC1LG_0LD0LB_0RE1LF_0RA1RE_1LD0LE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24432184). vm_cast_no_check (eq_refl (Some true)). Qed.
