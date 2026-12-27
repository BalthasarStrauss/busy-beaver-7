(* BSIM7_5869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66719880146631 ops=36660491 p=12 *)
Lemma bsim_5869_00 : halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_1LE1LD_1LB0LD_1RA0RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36660507). vm_cast_no_check (eq_refl (Some true)). Qed.
