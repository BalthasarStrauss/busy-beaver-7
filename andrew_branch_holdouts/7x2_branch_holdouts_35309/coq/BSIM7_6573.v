(* BSIM7_6573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1634629756182057 ops=121136559 p=12 *)
Lemma bsim_6573_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LB0LD_0RF1RA_0LA0LD_0RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 121136575). vm_cast_no_check (eq_refl (Some true)). Qed.
