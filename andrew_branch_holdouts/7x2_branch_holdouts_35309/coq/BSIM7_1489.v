(* BSIM7_1489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=508892620683 ops=2741807 p=12 *)
Lemma bsim_1489_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_1LC0RF_1RG---_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2741823). vm_cast_no_check (eq_refl (Some true)). Qed.
